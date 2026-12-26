//! Collect untrusted certificates from compiled Lean evaluation and render the
//! per-point kernel checks used by the proof command.
use nocompiler_proof::lean_runtime::{self, Completion, Limits, Mode};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::Path,
};

const TAG_STRIDE: usize = 1_000_000;
const ENTRY: usize = TAG_STRIDE - 1;
const DEPTH: &str = "set_option maxRecDepth 100000 in";

#[derive(Default)]
struct Table {
    certificates: Vec<String>,
    splits: Vec<String>,
    entails: Vec<String>,
}

impl Table {
    fn render(&self) -> String {
        format!(
            ".table [{}] [{}] [{}]",
            self.certificates.join(", "),
            self.splits.join(", "),
            self.entails.join(", ")
        )
    }
}

fn functions(input: &str) -> Result<Vec<(&str, usize)>, String> {
    let mut found = Vec::new();
    let mut name = None;
    for line in input.lines() {
        if let Some(f) = line
            .strip_prefix("def fn_")
            .and_then(|s| s.strip_suffix(" : Fn where"))
        {
            if name.replace(f).is_some() {
                return Err("certgen: function has no declared size".into());
            }
        } else if let Some(size) = line.strip_prefix("  size := ")
            && let Some(f) = name.take()
        {
            let n = size
                .parse::<usize>()
                .map_err(|_| format!("certgen: invalid size for {f}"))?;
            if n > ENTRY {
                return Err(format!(
                    "certgen: instruction count exceeds tag space for {f}"
                ));
            }
            found.push((f, n));
        }
    }
    if name.is_some() || found.is_empty() {
        return Err("certgen: no complete function records".into());
    }
    Ok(found)
}

fn logging_module(input: &str, funcs: &[(&str, usize)]) -> String {
    let mut out = input.to_owned();
    for (i, (f, _)) in funcs.iter().enumerate() {
        let tag = i * TAG_STRIDE;
        let _ = write!(
            out,
            r#"
def fnlog_{f} : Fn :=
  {{ fn_{f} with
    types := fn_{f}.types.map (fun p => (p.1, {{ p.2 with certs := .log ({tag} + p.1) }})),
    entryCerts := .log {entry} }}

#eval show IO Unit from do
  let t ← IO.monoMsNow
  let z := t - t
  IO.println s!"DONE {f} {{fnlog_{f}.structOk && fnlog_{f}.edge none fnlog_{f}.initTy z}} {{(List.range fnlog_{f}.size).map (fun k => fnlog_{f}.instr code (k + z))}}"
"#,
            entry = tag + ENTRY
        );
    }
    out
}

fn short(text: &str) -> String {
    text.replace("NoCompiler.Typed.", "")
        .replace("NoCompiler.Logic.", "")
}

enum Hint {
    Certificate(String),
    Split(String),
    Entails(String),
}

fn parse_hint(line: &str) -> Option<(usize, Hint)> {
    let mut parts = line.splitn(3, ' ');
    let kind = parts.next()?;
    let tag = parts.next()?.parse().ok()?;
    let body = parts.next()?;
    let hint = match kind {
        "CERT" => {
            let (count, content) = body.split_once(' ')?;
            let mut pieces = content.split(" ::: ");
            let (goal, keep, cert) = (pieces.next()?, pieces.next()?, pieces.next()?);
            if pieces.next().is_some() || !cert.trim_end().ends_with(']') {
                return None;
            }
            Hint::Certificate(format!("({}, {count}, {keep}, {cert})", short(goal)))
        }
        "SPLIT" => {
            let (index, rest) = body.split_once(' ')?;
            let (split, goal) = rest.split_at(rest.find(']')? + 1);
            Hint::Split(format!(
                "({}, {index}, {})",
                short(goal.trim_start()),
                short(split)
            ))
        }
        "ENT" => Hint::Entails(short(body)),
        _ => return None,
    };
    Some((tag, hint))
}

fn read_tables(output: &str, funcs: &[(&str, usize)]) -> Vec<BTreeMap<usize, Table>> {
    let mut tables: Vec<_> = (0..funcs.len()).map(|_| BTreeMap::new()).collect();
    let mut seen: Vec<BTreeSet<(usize, u8, String)>> =
        (0..funcs.len()).map(|_| BTreeSet::new()).collect();
    for line in output.lines() {
        let Some((tag, hint)) = parse_hint(line) else {
            continue;
        };
        let (function, point) = (tag / TAG_STRIDE, tag % TAG_STRIDE);
        let Some((_, size)) = funcs.get(function) else {
            continue;
        };
        if point != ENTRY && point >= *size {
            continue;
        }
        let (tag, text) = match hint {
            Hint::Certificate(text) => (0, text),
            Hint::Split(text) => (1, text),
            Hint::Entails(text) => (2, text),
        };
        if seen[function].insert((point, tag, text.clone())) {
            let table: &mut Table = tables[function].entry(point).or_default();
            match tag {
                0 => table.certificates.push(text),
                1 => table.splits.push(text),
                _ => table.entails.push(text),
            }
        }
    }
    tables
}

/// Build a balanced tree of applications of already checked consecutive ranges.
fn join_chunks(chunks: &[(usize, usize, String)], predicate: &str) -> String {
    if let [(_, _, proof)] = chunks {
        return proof.clone();
    }
    let (left, right) = chunks.split_at(chunks.len() / 2);
    let start = chunks[0].0;
    let left_len: usize = left.iter().map(|range| range.1).sum();
    let right_len: usize = right.iter().map(|range| range.1).sum();
    format!(
        "(NoCompiler.Typed.rangeAll_join (p := {predicate}) (start := {start}) \
         (m := {left_len}) (n := {right_len}) {} {})",
        join_chunks(left, predicate),
        join_chunks(right, predicate),
    )
}

fn write_function(
    out: &mut String,
    f: &str,
    size: usize,
    tables: &BTreeMap<usize, Table>,
    indexed: Option<&BTreeSet<usize>>,
) {
    out.push_str("\n-- nocompiler-certificate: record\n");
    let mut rows = Vec::new();
    for (point, table) in tables.iter().filter(|(point, _)| **point != ENTRY) {
        let _ = writeln!(
            out,
            "set_option maxHeartbeats 0 in\ndef certs_{f}_{point} : CertMode := {}\n",
            table.render()
        );
        rows.push(format!("({point}, certs_{f}_{point})"));
    }
    let _ = writeln!(
        out,
        "\ndef certs_{f} : List (Nat × CertMode) := [{}]",
        rows.join(", ")
    );
    let types = if let Some(points) = indexed {
        let mut slots = Vec::with_capacity(size);
        for point in 0..size {
            if points.contains(&point) {
                let table = if tables.contains_key(&point) {
                    format!("certs_{f}_{point}")
                } else {
                    "(.table [])".to_owned()
                };
                let _ = writeln!(
                    out,
                    "def checked_ty_{f}_{point} : Ty := {{ ty_{f}_{point} with certs := {table} }}"
                );
                slots.push(format!("some checked_ty_{f}_{point}"));
            } else {
                slots.push("none".to_owned());
            }
        }
        format!("types := [], indexedTypes := some #[{}]", slots.join(", "))
    } else {
        format!(
            "types := fn_{f}.types.map (fun p => (p.1, {{ p.2 with certs := (certs_{f}.lookup p.1).getD (.table []) }}))"
        )
    };
    let _ = write!(
        out,
        r#"
{DEPTH}
def fnc_{f} : Fn :=
  {{ fn_{f} with
    {types},
    entryCerts := {entry} }}

-- nocompiler-certificate: part
{DEPTH}
theorem chk_{f}_s : (fnc_{f}.structOk && fnc_{f}.edge none fnc_{f}.initTy 0) = true := by
  decide +kernel
"#,
        entry = tables
            .get(&ENTRY)
            .map_or_else(|| Table::default().render(), Table::render),
    );
    const CHUNK: usize = 16;
    let predicate = format!("fnc_{f}.instr code");
    let mut chunks = Vec::new();
    for start in (0..size).step_by(CHUNK) {
        let len = CHUNK.min(size - start);
        out.push_str("\n-- nocompiler-certificate: part\n");
        for point in start..start + len {
            if indexed.is_some_and(|points| points.contains(&point)) {
                let _ = writeln!(
                    out,
                    "\n{DEPTH}\ntheorem chk_{f}_{point} : fnc_{f}.instr code {point} = true := \
                     \n  Fn.instr_of_type fnc_{f} (S := checked_ty_{f}_{point}) rfl (by decide +kernel)"
                );
            } else {
                let _ = writeln!(
                    out,
                    "\n{DEPTH}\ntheorem chk_{f}_{point} : fnc_{f}.instr code {point} = true := by decide +kernel"
                );
            }
        }
        let name = format!("chk_{f}_chunk_{start}");
        let points = (start..start + len)
            .map(|point| {
                let proof = format!(
                    "(NoCompiler.Typed.rangeAll_single (p := {predicate}) (k := {point}) chk_{f}_{point})"
                );
                (point, 1, proof)
            })
            .collect::<Vec<_>>();
        let _ = writeln!(
            out,
            "\n{DEPTH}\ntheorem {name} : (List.range' {start} {len}).all (fnc_{f}.instr code) = true :=\n  {}",
            join_chunks(&points, &predicate)
        );
        chunks.push((start, len, name));
    }
    let checks = if chunks.is_empty() {
        format!("(NoCompiler.Typed.rangeAll_zero (fnc_{f}.instr code))")
    } else {
        join_chunks(&chunks, &predicate)
    };
    let _ = writeln!(
        out,
        "\n-- nocompiler-certificate: final\n{DEPTH}\ntheorem chk_{f} : fnc_{f}.check code = true :=\n  Fn.check_of_parts_n _ (n := {size}) rfl chk_{f}_s {checks}\n\n#print axioms chk_{f}\n"
    );
}

fn write_program(out: &mut String, input: &str) -> Result<(), String> {
    let entries = input
        .lines()
        .find_map(|line| {
            line.strip_prefix("def prog : List Fn := [")?
                .strip_suffix(']')
        })
        .ok_or("certgen: no program definition")?;
    let funcs: Vec<_> = entries
        .split(',')
        .map(|name| {
            name.trim()
                .strip_prefix("fn_")
                .ok_or("certgen: malformed program entry")
        })
        .collect::<Result<_, _>>()?;
    let instances = funcs
        .iter()
        .map(|name| format!("fnc_{name}"))
        .collect::<Vec<_>>()
        .join(", ");
    let checks = funcs
        .iter()
        .map(|name| format!("chk_{name}"))
        .collect::<Vec<_>>()
        .join(", ");
    let external = input.lines().any(|line| line.starts_with("def ext : Env"));
    let environment = if external { "ext" } else { "[]" };
    let _ = write!(
        out,
        r#"
def progc : List Fn := [{instances}]

{DEPTH}
theorem prog_checked : Prog.check code {environment} progc = true := by
  simp only [progc, Prog.check, NoCompiler.Typed.checkProgram, {checks}, Bool.true_and]
  decide +kernel
"#
    );
    if external {
        out.push_str(
            r#"
theorem prog_meets_rel (T : TokEnv) (hE : ∀ e ∈ ext, Meets code e.2.2 e.1 T e.2.1) :
    ∀ e ∈ Prog.env ext progc, Meets code e.2.2 e.1 T e.2.1 :=
  Prog.check_sound progc ext hE prog_checked

#print axioms prog_meets_rel
"#,
        );
    } else {
        out.push_str(
            r#"
theorem prog_meets (T : TokEnv) :
    ∀ e ∈ Prog.env [] progc, Meets code e.2.2 e.1 T e.2.1 :=
  Prog.check_sound_closed prog_checked

#print axioms prog_meets
"#,
        );
    }
    Ok(())
}

/// The AArch64 certificate path: the record of an AArch64 file (`a64::export`, with its `def
/// code`) gets, per function, the per-point kernel theorems over `fnc_<f>` (the same logging
/// and tables as RISC-V) and `meets_<f>` from `ISA.AArch64.Typed.Fn.check_sound`, in place of RISC-V's
/// whole-program theorem.
pub fn generate_a64(lean_dir: &Path, input: &str) -> Result<String, String> {
    generate_a64_with_limits(lean_dir, input, Limits::default())
}

pub(crate) fn generate_a64_with_limits(
    lean_dir: &Path,
    input: &str,
    limits: Limits<'_>,
) -> Result<String, String> {
    let input = input.split_once("\n#eval").map_or(input, |(base, _)| base);
    if !input
        .lines()
        .any(|line| line.starts_with("def code : Code"))
    {
        return Err("certgen: no linked code definition".into());
    }
    let funcs = functions(input)?;
    let output = evaluate(lean_dir, &logging_module(input, &funcs), limits)
        .map_err(|e| format!("certgen: {e}"))?;
    let tables = read_tables(&output, &funcs);
    let mut module = input.to_string();
    module.push('\n');
    // a program with calls (`def prog`, callee first): the functions with calls get their
    // theorem from the program's (`Prog.meets_of_mem`) over the certificate records
    let prog: Option<Vec<String>> = input.lines().find_map(|l| {
        let r = l
            .strip_prefix("def prog : List Fn := [")?
            .strip_suffix(']')?;
        Some(
            r.split(", ")
                .filter(|n| !n.is_empty())
                .map(|n| n.trim_start_matches("fn_").to_string())
                .collect(),
        )
    });
    let with_calls = |f: &str| {
        let head = format!("def fn_{f} : Fn where");
        input
            .split(&head)
            .nth(1)
            .and_then(|rest| rest.split("\n\n").next())
            .is_some_and(|body| body.contains("\n  callees := ["))
    };
    let mut called: Vec<String> = Vec::new();
    for ((function, size), tables) in funcs.into_iter().zip(tables) {
        let prefix = format!("def ty_{function}_");
        let points: BTreeSet<_> = input
            .lines()
            .filter_map(|line| {
                let (point, _) = line.strip_prefix(&prefix)?.split_once(" : Ty :=")?;
                point.parse::<usize>().ok().filter(|&point| point < size)
            })
            .collect();
        write_function(
            &mut module,
            function,
            size,
            &tables,
            (!points.is_empty()).then_some(&points),
        );
        if with_calls(function) {
            called.push(function.to_string());
            continue;
        }
        // a `partial` signature (`isPartial := true` in its `sig_` line)
        let partial = input.lines().any(|l| {
            l.starts_with(&format!("def sig_{function} : Sig :="))
                && l.contains("isPartial := true")
        });
        if partial {
            let _ = write!(
                module,
                r#"
theorem meets_{function} (T : TokEnv) :
    MeetsFP code [(fnc_{function}.entry, 4 * fnc_{function}.size)] fnc_{function}.entry T fnc_{function}.sig :=
  Fn.check_soundP0 fnc_{function} code T chk_{function}

#print axioms meets_{function}
"#
            );
            continue;
        }
        let _ = write!(
            module,
            r#"
theorem meets_{function} (T : TokEnv) :
    Meets code [(fnc_{function}.entry, 4 * fnc_{function}.size)] fnc_{function}.entry T fnc_{function}.sig :=
  Fn.check_sound fnc_{function} code T chk_{function}

#print axioms meets_{function}
"#
        );
    }
    if let Some(prog) = prog.filter(|_| !called.is_empty()) {
        let names: Vec<String> = prog.iter().map(|f| format!("fnc_{f}")).collect();
        let chks: Vec<String> = prog.iter().map(|f| format!("chk_{f}")).collect();
        let ext = !input.contains("def ext : Lib := []");
        let (hyp, arg) = if ext {
            (" (hE : Lib.Ok code T ext)", "hE")
        } else {
            ("", "(Lib.ok_nil code T)")
        };
        let _ = write!(
            module,
            r#"
def progc : List Fn := [{}]

set_option maxRecDepth 100000 in
theorem progc_checked : Prog.check code ext progc = true := by
  simp only [progc, Prog.check, NoCompiler.Typed.checkProgram, {}, Bool.true_and]
  decide +kernel
"#,
            names.join(", "),
            chks.join(", ")
        );
        for function in called.iter().filter(|f| prog.contains(f)) {
            let _ = write!(
                module,
                r#"
theorem meets_{function} (T : TokEnv){hyp} :
    ∃ D, MeetsFA code D fnc_{function}.entry T fnc_{function}.sig :=
  Prog.meets_of_mem progc_checked {arg} (by simp [progc])

#print axioms meets_{function}
"#
            );
        }
    }
    Ok(module)
}

/// The certificates a log run prints for one function (function index 0, so a tag is the point):
/// `module` evaluates the function's checks with every type in `CertMode.log k` (point `k`; the
/// entry edge `999999`) and prints `DONE <function> …`. For a module that is not the record's own
/// check (e.g. a copy table's `pointOk`, benchmarks/memory-safety/musl-rv64 `tabcerts.py`).
pub struct LogTables {
    /// The run's `DONE <function> …` line, after the function name.
    pub done: String,
    /// Per point (`None` = the entry edge), the `CertMode` literal `.table [..] [..] [..]`.
    pub tables: BTreeMap<Option<usize>, String>,
}

/// Run `module` (`lake lean`, `LEAN_TIMEOUT` / `CERTGEN_MEM` as for `generate`) and collect
/// [`LogTables`] for `function` of `size` points.
pub fn log_tables(
    lean_dir: &Path,
    module: &str,
    function: &str,
    size: usize,
) -> Result<LogTables, String> {
    if size > ENTRY {
        return Err(format!("certgen: {function}: size exceeds tag space"));
    }
    let output =
        evaluate(lean_dir, module, Limits::default()).map_err(|e| format!("certgen: {e}"))?;
    let prefix = format!("DONE {function} ");
    let done = output
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .ok_or_else(|| format!("certgen: the run printed no `DONE {function}` line"))?
        .to_owned();
    let tables = read_tables(&output, &[(function, size)])
        .pop()
        .unwrap_or_default()
        .into_iter()
        .map(|(point, table)| ((point != ENTRY).then_some(point), table.render()))
        .collect();
    Ok(LogTables { done, tables })
}

pub fn generate(lean_dir: &Path, input: &str) -> Result<String, String> {
    generate_with_limits(lean_dir, input, Limits::default())
}

pub(crate) fn generate_with_limits(
    lean_dir: &Path,
    input: &str,
    limits: Limits<'_>,
) -> Result<String, String> {
    let Rv64Certificates {
        shared: mut module,
        checks: functions,
    } = generate_rv64(lean_dir, input, limits)?;
    for (_, checks) in functions {
        module.push_str(&checks);
    }
    write_program(
        &mut module,
        input.split_once("\n#eval").map_or(input, |(base, _)| base),
    )?;
    Ok(module)
}

pub(crate) struct Rv64Certificates {
    pub shared: String,
    pub checks: Vec<(String, String)>,
}

pub(crate) fn generate_rv64(
    lean_dir: &Path,
    input: &str,
    limits: Limits<'_>,
) -> Result<Rv64Certificates, String> {
    let input = input.split_once("\n#eval").map_or(input, |(base, _)| base);
    if !input
        .lines()
        .any(|line| line.starts_with("def code : Code"))
    {
        return Err("certgen: no linked code definition".into());
    }
    let funcs = functions(input)?;
    let output = evaluate(lean_dir, &logging_module(input, &funcs), limits)
        .map_err(|e| format!("certgen: {e}"))?;
    let tables = read_tables(&output, &funcs);
    let checks = funcs
        .into_iter()
        .zip(tables)
        .map(|((function, size), tables)| {
            let mut checks = String::new();
            write_function(&mut checks, function, size, &tables, None);
            (function.to_owned(), checks)
        })
        .collect();
    Ok(Rv64Certificates {
        shared: format!("{input}\n"),
        checks,
    })
}

fn evaluate(
    lean_dir: &Path,
    module: &str,
    limits: Limits<'_>,
) -> Result<String, Box<dyn std::error::Error>> {
    let tmp = lean_runtime::workspace("nocompiler-cert-", None)?;
    let lean = tmp.path().join("Log.lean");
    fs::write(&lean, module)?;
    let memory = std::env::var("CERTGEN_MEM").ok().filter(|s| !s.is_empty());
    let timeout = if let Some(seconds) = limits.wall_secs {
        seconds
    } else {
        match std::env::var("LEAN_TIMEOUT") {
            Ok(value) => value.parse()?,
            Err(_) => 900,
        }
    };
    let job = lean_runtime::run(
        lean_dir,
        &lean,
        Mode::Build,
        Limits {
            wall_secs: Some(timeout),
            memory: limits.memory.or(memory.as_deref()),
            scope_secs: Some(timeout.saturating_add(5)),
            ..Limits::default()
        },
    );
    if job.completion == Completion::Timeout {
        return Err(format!("Lean certificate collection timed out after {timeout}s").into());
    }
    if !job.success() {
        let diagnostic = job.diagnostic();
        return Err(if diagnostic.is_empty() {
            format!("Lean certificate collection exit status: {}", job.rc)
        } else {
            diagnostic.to_owned()
        }
        .into());
    }
    // A failed search for one point is not evidence. The kernel checks the resulting module.
    Ok(job.out)
}

#[cfg(test)]
mod log_table_tests {
    use super::*;

    /// The tables the retired lean/scripts/certgen.py (`parse_log` + `table`) wrote for this log, which
    /// `safe cert-tables` replaces: duplicates dropped, a broken line ignored, the entry tag.
    #[test]
    fn tables_match_the_python_generator() {
        let log = "CERT 3 2 NoCompiler.Typed.STy.le x y ::: [0, 1] ::: [CStep.a 1]\n\
                   CERT 3 2 NoCompiler.Typed.STy.le x y ::: [0, 1] ::: [CStep.a 1]\n\
                   CERT 3 1 goal2 ::: [0] ::: [CStep.b]\n\
                   CERT 5 1 broken ::: [0]\n\
                   SPLIT 3 1 [none, some 2] NoCompiler.Typed.g3\n\
                   ENT 3 NoCompiler.Typed.e3\n\
                   SPLIT 6 0 [none] g6\n\
                   ENT 7 e7\n\
                   CERT 999999 0 entrygoal ::: [] ::: [CStep.c]\n\
                   DONE f true [true, true]\n";
        let tables = read_tables(log, &[("f", 8)]).pop().unwrap();
        let rendered: Vec<_> = tables.iter().map(|(k, t)| (*k, t.render())).collect();
        assert_eq!(
            rendered,
            [
                (
                    3,
                    ".table [(STy.le x y, 2, [0, 1], [CStep.a 1]), (goal2, 1, [0], [CStep.b])] \
                     [(g3, 1, [none, some 2])] [e3]"
                        .to_owned()
                ),
                (6, ".table [] [(g6, 0, [none])] []".to_owned()),
                (7, ".table [] [] [e7]".to_owned()),
                (
                    ENTRY,
                    ".table [(entrygoal, 0, [], [CStep.c])] [] []".to_owned()
                ),
            ]
        );
    }
}
