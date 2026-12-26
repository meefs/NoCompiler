//! Block layout of the Thumb assembly for the checkers' loop rule.
//!
//! The Lean checker reads loops off the address order (`Fn.edgeOk`): a branch to a lower address
//! must be the back edge of a loop interval `[head, last]` whose measure decreases, and the Rust
//! checker rejects an edge into the middle of such an interval. llc's block placement often puts
//! a shared exit or join block, or a rotated loop's head, below the code that branches to it:
//! the CFG is reducible, but a branch that is not a back edge goes to a lower address.
//!
//! `layout` reorders the blocks of such a function into a weak topological order: each natural
//! loop is contiguous with its head first, and every other edge goes to a higher address. It keeps
//! llc's order wherever that order is already one. A fallthrough that no longer reaches its
//! successor gets an explicit `b`; a `cbz`/`cbnz` (forward, at most 126 bytes) whose target may be
//! out of reach becomes the inverted `cbz`/`cbnz` over a `b`. The rewritten assembly is what gets
//! assembled and linked, so the checked image is this layout. A function with data in its body,
//! predicated or computed branches, a branch to an unknown label, or an irreducible CFG is left
//! as it is.

use std::collections::{BTreeMap, BTreeSet};

/// One basic block: the source lines (labels, directives, instructions) in order.
#[derive(Debug, Clone)]
struct Block {
    lines: Vec<String>,
    /// A label that branches can name (`.LBB0_3`), if the block has one.
    label: Option<String>,
    /// Index of the branch instruction ending the block, if any (into `lines`).
    branch: Option<usize>,
    /// Target label of that branch.
    target: Option<String>,
    /// Whether control reaches the next block in llc's order.
    falls_through: bool,
    /// `cbz`/`cbnz` ending the block: (mnemonic, register).
    cbz: Option<(String, String)>,
}

const CONDITIONS: [&str; 14] = [
    "eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt",
];
const CONDITIONS2: [&str; 2] = ["gt", "le"];

fn mnemonic(line: &str) -> Option<(&str, &str)> {
    let t = line.trim();
    if t.is_empty()
        || t.starts_with('.')
        || t.starts_with('@')
        || t.starts_with("#:")
        || t.ends_with(':')
    {
        return None;
    }
    let (op, rest) = t.split_once(char::is_whitespace).unwrap_or((t, ""));
    Some((op, rest.trim()))
}

/// `b`, `b.w`, `b.n`: unconditional branch.
fn is_b(op: &str) -> bool {
    matches!(op, "b" | "b.w" | "b.n")
}

/// `bne`, `bne.w`, ...: conditional branch.
fn is_bcc(op: &str) -> bool {
    let op = op
        .strip_suffix(".w")
        .or_else(|| op.strip_suffix(".n"))
        .unwrap_or(op);
    op.strip_prefix('b')
        .is_some_and(|c| CONDITIONS.contains(&c) || CONDITIONS2.contains(&c))
}

fn is_return(op: &str, rest: &str) -> bool {
    (matches!(op, "pop" | "pop.w") && rest.contains("pc")) || (op == "bx" && rest == "lr")
}

fn is_trap(line: &str) -> bool {
    line.trim().starts_with(".inst") && line.contains("0xdefe")
}

/// Instructions that this pass does not lay out around: computed control flow (a table branch,
/// `bx` through a register other than `lr`, a write to `pc` other than `pop {..., pc}`).
fn unsupported(op: &str, rest: &str) -> bool {
    let base = op.split('.').next().unwrap_or(op);
    let dest_pc = rest.split(',').next().is_some_and(|d| d.trim() == "pc");
    matches!(base, "tbb" | "tbh")
        || (base == "bx" && rest != "lr")
        || (dest_pc && !matches!(base, "pop" | "cmp" | "cmn" | "tst" | "teq"))
        || (base.starts_with("ldm") && rest.contains("pc"))
}

/// In an IT block: any branch, return or write to `pc` (this pass splits blocks only after an
/// unpredicated one).
fn predicated_control(op: &str, rest: &str) -> bool {
    let base = op.split('.').next().unwrap_or(op);
    (base.starts_with('b') && !base.starts_with("bic") && !base.starts_with("bf"))
        || (base.starts_with("cb"))
        || rest.contains("pc")
}

fn is_data(line: &str) -> bool {
    let t = line.trim();
    [
        ".long", ".short", ".byte", ".word", ".zero", ".ascii", ".asciz", ".space", ".fill",
    ]
    .iter()
    .any(|d| t.starts_with(d))
        || t.starts_with(".LCPI")
        || t.starts_with(".LJTI")
}

fn is_label(line: &str) -> Option<&str> {
    let t = line.trim();
    let name = t.strip_suffix(':')?;
    (!name.is_empty() && !name.contains(char::is_whitespace)).then_some(name)
}

/// Branch target labels are llc's block labels.
fn is_block_label(name: &str) -> bool {
    name.starts_with(".LBB")
}

/// Split a function body into blocks; None when the function is left as it is.
fn blocks(body: &[String]) -> Option<Vec<Block>> {
    let mut out: Vec<Block> = Vec::new();
    let mut cur = Block {
        lines: Vec::new(),
        label: None,
        branch: None,
        target: None,
        falls_through: true,
        cbz: None,
    };
    let mut has_instr = false;
    let mut in_it = 0usize;
    for line in body {
        if is_data(line) {
            return None;
        }
        if let Some(name) = is_label(line)
            && is_block_label(name)
        {
            if has_instr || cur.label.is_some() {
                out.push(cur);
                cur = Block {
                    lines: Vec::new(),
                    label: None,
                    branch: None,
                    target: None,
                    falls_through: true,
                    cbz: None,
                };
                has_instr = false;
            }
            cur.label = Some(name.to_owned());
            cur.lines.push(line.clone());
            continue;
        }
        let Some((op, rest)) = mnemonic(line) else {
            if is_trap(line) {
                cur.lines.push(line.clone());
                cur.falls_through = false;
                out.push(cur);
                cur = Block {
                    lines: Vec::new(),
                    label: None,
                    branch: None,
                    target: None,
                    falls_through: true,
                    cbz: None,
                };
                has_instr = false;
                continue;
            }
            cur.lines.push(line.clone());
            continue;
        };
        if unsupported(op, rest) {
            return None;
        }
        if op.starts_with("it") && op.len() <= 5 && op[2..].chars().all(|c| c == 't' || c == 'e') {
            in_it = op.len() - 1;
            cur.lines.push(line.clone());
            has_instr = true;
            continue;
        }
        let predicated = in_it > 0;
        in_it = in_it.saturating_sub(1);
        if predicated && predicated_control(op, rest) {
            return None;
        }
        let branch = is_b(op) || is_bcc(op) || matches!(op, "cbz" | "cbnz");
        let ret = is_return(op, rest);
        cur.lines.push(line.clone());
        has_instr = true;
        if branch || ret {
            if branch {
                let target = rest.rsplit(',').next()?.trim().to_owned();
                if !is_block_label(&target) {
                    return None;
                }
                cur.branch = Some(cur.lines.len() - 1);
                cur.target = Some(target);
                if matches!(op, "cbz" | "cbnz") {
                    let reg = rest.split(',').next()?.trim().to_owned();
                    cur.cbz = Some((op.to_owned(), reg));
                }
            }
            cur.falls_through = !(is_b(op) || ret);
            out.push(cur);
            cur = Block {
                lines: Vec::new(),
                label: None,
                branch: None,
                target: None,
                falls_through: true,
                cbz: None,
            };
            has_instr = false;
        }
    }
    if !cur.lines.is_empty() {
        match out.last_mut() {
            // directives and debug labels after the last branch: not a block of their own
            Some(last) if !has_instr && cur.label.is_none() => last.lines.extend(cur.lines),
            _ => out.push(cur),
        }
    }
    Some(out)
}

/// Successor block indices of each block.
fn successors(blocks: &[Block]) -> Option<Vec<Vec<usize>>> {
    let index: BTreeMap<&str, usize> = blocks
        .iter()
        .enumerate()
        .filter_map(|(i, b)| Some((b.label.as_deref()?, i)))
        .collect();
    blocks
        .iter()
        .enumerate()
        .map(|(i, b)| {
            let mut next = Vec::new();
            if let Some(t) = &b.target {
                next.push(*index.get(t.as_str())?);
            }
            if b.falls_through && i + 1 < blocks.len() {
                next.push(i + 1);
            }
            Some(next)
        })
        .collect()
}

/// Dominator sets (iterative; functions are small).
fn dominators(succ: &[Vec<usize>]) -> Vec<BTreeSet<usize>> {
    let n = succ.len();
    let mut preds = vec![Vec::new(); n];
    for (i, s) in succ.iter().enumerate() {
        for &j in s {
            preds[j].push(i);
        }
    }
    let all: BTreeSet<usize> = (0..n).collect();
    let mut dom = vec![all; n];
    dom[0] = BTreeSet::from([0]);
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..n {
            let mut new: Option<BTreeSet<usize>> = None;
            for &p in &preds[i] {
                new = Some(match new {
                    None => dom[p].clone(),
                    Some(acc) => acc.intersection(&dom[p]).copied().collect(),
                });
            }
            let mut new = new.unwrap_or_default();
            new.insert(i);
            if new != dom[i] {
                dom[i] = new;
                changed = true;
            }
        }
    }
    dom
}

/// The weak topological order: None when the CFG is irreducible.
fn order(succ: &[Vec<usize>]) -> Option<Vec<usize>> {
    let n = succ.len();
    let dom = dominators(succ);
    // reachable blocks only: an unreachable block keeps its place after its llc predecessor
    let mut reach = vec![false; n];
    let mut stack = vec![0];
    while let Some(i) = stack.pop() {
        if !std::mem::replace(&mut reach[i], true) {
            stack.extend(succ[i].iter().copied());
        }
    }
    if reach.iter().any(|r| !r) {
        return None;
    }
    let back = |u: usize, v: usize| dom[u].contains(&v);
    // natural loop of each head
    let mut body: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for (u, next) in succ.iter().enumerate() {
        for &v in next {
            if back(u, v) {
                let set = body.entry(v).or_insert_with(|| BTreeSet::from([v]));
                let mut work = vec![u];
                while let Some(x) = work.pop() {
                    if set.insert(x) {
                        for (p, s) in succ.iter().enumerate() {
                            if s.contains(&x) && p != v {
                                work.push(p);
                            }
                        }
                    }
                }
            }
        }
    }
    // reducible: the graph without back edges is acyclic
    let mut indeg = vec![0usize; n];
    for (u, next) in succ.iter().enumerate() {
        for &v in next {
            if !back(u, v) {
                indeg[v] += 1;
            }
        }
    }
    let mut seen = 0;
    let mut ready: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    while let Some(u) = ready.pop() {
        seen += 1;
        for &v in &succ[u] {
            if !back(u, v) {
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    ready.push(v);
                }
            }
        }
    }
    if seen != n {
        return None;
    }
    let mut out = Vec::with_capacity(n);
    place(&(0..n).collect(), None, succ, &body, &back, &mut out);
    (out.len() == n).then_some(out)
}

/// Lay out `nodes` (a loop body with head `head`, or the whole function): its outermost inner
/// loops as single items, in a topological order of the edges that are not back edges, the
/// smallest llc index first among the ready ones; each loop then laid out the same way.
fn place(
    nodes: &BTreeSet<usize>,
    head: Option<usize>,
    succ: &[Vec<usize>],
    body: &BTreeMap<usize, BTreeSet<usize>>,
    back: &dyn Fn(usize, usize) -> bool,
    out: &mut Vec<usize>,
) {
    // the item of each node: the head of the outermost loop in `nodes` (not `head`'s own) that
    // contains it, or the node itself
    let item = |x: usize| -> usize {
        body.iter()
            .filter(|(h, b)| Some(**h) != head && nodes.contains(h) && b.contains(&x))
            .max_by_key(|(_, b)| b.len())
            .map_or(x, |(h, _)| *h)
    };
    let items: BTreeSet<usize> = nodes.iter().map(|&x| item(x)).collect();
    let mut indeg: BTreeMap<usize, usize> = items.iter().map(|&i| (i, 0)).collect();
    let mut edges: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for &u in nodes {
        for &v in &succ[u] {
            if !nodes.contains(&v) || back(u, v) {
                continue;
            }
            let (a, b) = (item(u), item(v));
            if a != b && edges.entry(a).or_default().insert(b) {
                *indeg.get_mut(&b).unwrap() += 1;
            }
        }
    }
    let mut ready: BTreeSet<usize> = indeg
        .iter()
        .filter(|(_, d)| **d == 0)
        .map(|(i, _)| *i)
        .collect();
    if let Some(h) = head {
        // the head first (it has in-edges only from outside the body or back edges)
        ready = BTreeSet::from([h]);
    }
    while let Some(&i) = ready.iter().next() {
        ready.remove(&i);
        if Some(i) != head
            && body.contains_key(&i)
            && nodes.contains(&i)
            && item(i) == i
            && body[&i].len() > 1
        {
            place(&body[&i], Some(i), succ, body, back, out);
        } else {
            out.push(i);
        }
        for &j in edges.get(&i).into_iter().flatten() {
            let d = indeg.get_mut(&j).unwrap();
            *d -= 1;
            if *d == 0 {
                ready.insert(j);
            }
        }
    }
}

/// Upper bound of a block's code size in bytes (4 per instruction).
fn size_bound(lines: &[String]) -> usize {
    lines
        .iter()
        .filter(|l| mnemonic(l).is_some() || is_trap(l))
        .count()
        * 4
}

/// Lay out one function body; None when unchanged.
fn layout_function(body: &[String], fresh: &mut usize) -> Option<Vec<String>> {
    let mut bl = blocks(body)?;
    if bl.is_empty() {
        return None;
    }
    let succ = successors(&bl)?;
    let dom = dominators(&succ);
    let lower_non_back =
        (0..bl.len()).any(|u| succ[u].iter().any(|&v| v <= u && !dom[u].contains(&v)));
    if !lower_non_back {
        return None;
    }
    let ord = order(&succ)?;
    if ord.iter().copied().eq(0..bl.len()) || ord[0] != 0 {
        return None;
    }
    // labels for the blocks a new `b` names
    let mut need = BTreeSet::new();
    for (k, &i) in ord.iter().enumerate() {
        if bl[i].falls_through && i + 1 < bl.len() && ord.get(k + 1) != Some(&(i + 1)) {
            need.insert(i + 1);
        }
    }
    for &i in &need {
        if bl[i].label.is_none() {
            let name = format!(".Lnc_layout{}", *fresh);
            *fresh += 1;
            bl[i].lines.insert(0, format!("{name}:"));
            bl[i].label = Some(name);
            if let Some(b) = bl[i].branch.as_mut() {
                *b += 1;
            }
        }
    }
    let position: BTreeMap<usize, usize> = ord.iter().enumerate().map(|(k, &i)| (i, k)).collect();
    let index: BTreeMap<String, usize> = bl
        .iter()
        .enumerate()
        .filter_map(|(i, b)| Some((b.label.clone()?, i)))
        .collect();
    let mut out = Vec::new();
    for (k, &i) in ord.iter().enumerate() {
        let b = &bl[i];
        let mut lines = b.lines.clone();
        if let (Some((op, reg)), Some(at), Some(target)) = (&b.cbz, b.branch, &b.target) {
            let t = index[target];
            // bytes from after the cbz to the target, at most
            let reach = (position[&t] > k)
                .then(|| {
                    ord[k + 1..position[&t]]
                        .iter()
                        .map(|&j| size_bound(&bl[j].lines) + 4)
                        .sum::<usize>()
                })
                .filter(|&d| d + size_bound(&lines[at + 1..]) <= 120);
            if reach.is_none() {
                let skip = format!(".Lnc_layout{}", *fresh);
                *fresh += 1;
                let inverted = if op == "cbz" { "cbnz" } else { "cbz" };
                lines.splice(
                    at..=at,
                    [
                        format!("\t{inverted}\t{reg}, {skip}"),
                        format!("\tb\t{target}"),
                        format!("{skip}:"),
                    ],
                );
            }
        }
        for line in &mut lines {
            // let the assembler pick the branch width
            if let Some((op, rest)) = mnemonic(line)
                && (is_b(op) || is_bcc(op))
                && op.ends_with(".n")
            {
                *line = format!("\t{}\t{rest}", op.trim_end_matches(".n"));
            }
        }
        out.extend(lines);
        if b.falls_through && i + 1 < bl.len() && ord.get(k + 1) != Some(&(i + 1)) {
            out.push(format!("\tb\t{}", bl[i + 1].label.as_ref().unwrap()));
        }
    }
    Some(out)
}

/// Lay out every function of the assembly (see the module documentation): the new text and the
/// names of the functions whose layout changed.
pub fn layout(asm: &str) -> (String, Vec<String>) {
    let lines: Vec<String> = asm.lines().map(str::to_owned).collect();
    let mut out = Vec::with_capacity(lines.len());
    let mut changed = Vec::new();
    let mut fresh = 0usize;
    let mut i = 0;
    while i < lines.len() {
        let line = &lines[i];
        out.push(line.clone());
        i += 1;
        let Some(name) = line
            .trim()
            .strip_prefix(".type")
            .and_then(|r| r.trim().strip_suffix(",%function"))
        else {
            continue;
        };
        let name = name.trim().to_owned();
        // up to and including `NAME:`
        while i < lines.len() && is_label(&lines[i]) != Some(name.as_str()) {
            out.push(lines[i].clone());
            i += 1;
        }
        if i >= lines.len() {
            break;
        }
        out.push(lines[i].clone());
        i += 1;
        let start = i;
        while i < lines.len()
            && !is_label(&lines[i]).is_some_and(|l| l.starts_with(".Lfunc_end"))
            && !lines[i].trim().starts_with(".size")
        {
            i += 1;
        }
        let body = &lines[start..i];
        match layout_function(body, &mut fresh) {
            Some(new) => {
                out.extend(new);
                changed.push(name);
            }
            None => out.extend(body.iter().cloned()),
        }
    }
    let mut text = out.join("\n");
    if asm.ends_with('\n') {
        text.push('\n');
    }
    (text, changed)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn func(body: &str) -> String {
        format!(
            "\t.globl\tf\n\t.type\tf,%function\nf:\n{body}.Lfunc_end0:\n\t.size\tf, .Lfunc_end0-f\n"
        )
    }

    #[test]
    fn exit_block_above_the_loop_moves_below() {
        // mbedtls_asn1_get_len's shape: the loop at .LBB0_8 leaves with `b .LBB0_3`, a block
        // above it that is also reached from the entry: not a back edge. (Debug labels after
        // the last branch belong to the last block.)
        let asm = func(
            "\tpush\t{r4, lr}\n\tcmp\tr1, #0\n\tbmi\t.LBB0_4\n\tmovs\tr3, #1\n.LBB0_3:\n\tmov\tr0, r3\n\tpop\t{r4, pc}\n.LBB0_4:\n\tmovs\tr3, #0\n.LBB0_8:\n\tadds\tr3, #1\n\tsubs\tr1, #1\n\tbne\t.LBB0_8\n\tb\t.LBB0_3\n.Ltmp9:\n\t.loc\t3 59 1\n",
        );
        let (out, changed) = layout(&asm);
        assert_eq!(changed, ["f"]);
        let body: Vec<&str> = out.lines().map(str::trim).collect();
        let pos = |s: &str| body.iter().position(|l| *l == s).unwrap();
        // the exit block now follows the loop; the entry's fallthrough gets an explicit branch
        assert!(pos(".LBB0_3:") > pos("b\t.LBB0_3"));
        assert!(pos(".LBB0_8:") < pos(".LBB0_3:"));
        assert!(body.contains(&"b\t.LBB0_3"));
        // every branch to a lower address is the loop's back edge
        assert!(pos(".LBB0_8:") < pos("bne\t.LBB0_8"));
    }

    #[test]
    fn rotated_loop_gets_its_head_first() {
        // entry jumps to the loop test at the bottom, whose branch back to the body is not a back
        // edge: the head (the test) goes first.
        let asm = func(
            "\tmovs\tr2, #0\n\tb\t.LBB0_2\n.LBB0_1:\n\tadds\tr2, #1\n.LBB0_2:\n\tcmp\tr2, r1\n\tblt\t.LBB0_1\n\tmov\tr0, r2\n\tbx\tlr\n",
        );
        let (out, changed) = layout(&asm);
        assert_eq!(changed, ["f"]);
        let body: Vec<&str> = out.lines().map(str::trim).collect();
        let pos = |s: &str| body.iter().position(|l| *l == s).unwrap();
        assert!(pos(".LBB0_2:") < pos(".LBB0_1:"));
        // the body branches back to the head; the head's exit is a fallthrough made explicit
        let last_b = body.iter().rposition(|l| *l == "b\t.LBB0_2").unwrap();
        assert!(pos(".LBB0_1:") < last_b);
        assert!(body.iter().any(|l| l.starts_with("b\t.Lnc_layout")));
    }

    #[test]
    fn a_layout_already_in_order_is_kept() {
        let asm = func(
            "\tmovs\tr2, #0\n.LBB0_1:\n\tadds\tr2, #1\n\tcmp\tr2, r1\n\tblt\t.LBB0_1\n\tbx\tlr\n",
        );
        let (out, changed) = layout(&asm);
        assert!(changed.is_empty());
        assert_eq!(out, asm);
    }

    #[test]
    fn far_cbz_is_inverted_over_a_branch() {
        let filler = "\tnop\n".repeat(40);
        let asm = func(&format!(
            "\tcbz\tr0, .LBB0_3\n{filler}\tmovs\tr1, #1\n.LBB0_2:\n\tmov\tr0, r1\n\tbx\tlr\n.LBB0_3:\n\tmovs\tr1, #2\n\tsubs\tr0, #1\n\tbne\t.LBB0_3\n\tb\t.LBB0_2\n"
        ));
        let (out, changed) = layout(&asm);
        assert_eq!(changed, ["f"]);
        assert!(out.contains("\tcbnz\tr0, .Lnc_layout"));
        assert!(out.contains("\tb\t.LBB0_3"));
    }

    #[test]
    fn the_corpus_pair_is_one_layout_apart() {
        // tests/corpus/typed/thumb: llc's order (rejected [cfg]) laid out is the accepted file
        let llc = include_str!("../../../tests/corpus/typed/thumb/neg_layout_exit_above_loop.s");
        let want = include_str!("../../../tests/corpus/typed/thumb/layout_exit_after_loop.s");
        let (out, changed) = layout(llc);
        assert_eq!(changed, ["last_byte_llc"]);
        let ordered = |text: &str| -> Vec<String> {
            text.lines()
                .map(str::trim)
                .filter(|l| {
                    !l.is_empty()
                        && !l.starts_with('#')
                        && (!l.starts_with('.') || l.starts_with(".LBB"))
                })
                .map(|l| l.replace("last_byte_llc", "last_byte").replace('\t', " "))
                .collect()
        };
        assert_eq!(ordered(&out), ordered(want));
    }

    #[test]
    fn data_in_the_body_leaves_the_function_alone() {
        let asm = func(
            "\tb\t.LBB0_2\n.LBB0_1:\n\tbx\tlr\n.LBB0_2:\n\tb\t.LBB0_1\n\t.p2align\t2\n.LCPI0_0:\n\t.long\t5\n",
        );
        let (out, changed) = layout(&asm);
        assert!(changed.is_empty());
        assert_eq!(out, asm);
    }
}
