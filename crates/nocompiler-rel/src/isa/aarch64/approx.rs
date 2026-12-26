//! Error-bounded equivalence of AArch64 floating-point code (`--approx`; docs/specification/equivalence.md "AArch64"):
//! the declared floating-point outputs (`--fp-out ADDR`: a float stored at an address over the
//! entry registers) need only be finite and within the bound of each other, under the input ranges
//! (`--fp-in TERM:BOUND` or `TERM:LO..HI`: `dJ`/`sJ`, the low lane of vector register `J`, or
//! `[ADDR]`, the float in entry memory at `ADDR`; each a finite float in `[-BOUND, BOUND]` or
//! `[LO, HI]`). Everything else is
//! compared exactly. The theorem is `ISA.AArch64.Rel.Approx.ApproxEquiv`, by `checkA_sound`.
//!
//! Straight-line code, or one reduction loop (`--fp-trip xR:N`, `--fp-array xR:B`): the trip count
//! is assumed at most N and the bound grows with it (`ALoop`). Binary64 unless `--fp32`.

use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::Path;

use crate::equivalence::{Opts, Side};

/// The options of an approximate check.
#[derive(Clone, Debug, Default)]
pub struct ApproxArgs {
    pub contract_file: Option<String>,
    pub(crate) witness: Option<Witness>,
    pub(crate) stack_disjoint: Vec<String>,
    pub(crate) exact_outputs: Option<Vec<u8>>,
    /// The absolute error bound.
    pub eps: String,
    pub outs: Vec<String>,
    pub ins: Vec<String>,
    /// Inputs the two sides read differently: `A:B:DELTA`, `|A - B| <= DELTA` (`prox`).
    pub near: Vec<String>,
    pub fp32: bool,
    /// A reduction loop: trip-count register and its bound (`xR:N`).
    pub trip: Option<String>,
    /// The arrays it reads: base register and element bound (`xR:B`).
    pub arrays: Vec<String>,
    /// The accumulator's vector register.
    pub acc: Option<u32>,
    /// The accumulator's 64-bit lanes on each side (`L:R`, default `1:1`).
    pub lanes: Option<String>,
    /// A map loop's output array: its base register (`xR`), as many elements as the trip count.
    pub aout: Option<String>,
    /// The bound of every array's elements, the arrays read from the loop (`fill`).
    pub elem: Option<String>,
    /// `--fp-trip-multiple K`: the trip count is assumed a multiple of `K` (part of the
    /// specification, reported in `assumptions`; default 1).
    pub trip_mul: Option<u64>,
    /// `--approx-bound`: also search the least bound the check accepts (a report, `minEps`).
    pub bound: bool,
    /// `--approx-rel R`: the default tolerance's relative part.
    pub rel: Option<String>,
    /// `--fp-unroll K`: the right loop unrolled `K` times (K of its lanes' elements per
    /// iteration, the left loop run `K` times per iteration).
    pub unroll: Option<u32>,
    pub(crate) require_same_inputs: bool,
    /// With `unroll`: the right loop's counter register (`subs`, found by `fill`).
    pub ctr_r: Option<u8>,
    /// The right's remainder loop entered also from before its vector loop (`second_entry`).
    pub two_entry: bool,
    /// The left loop's counter when it is a copy of the trip count's register (`mov w8, w1`).
    pub ctr_l: Option<u32>,
}

/// The left file's floating-point contract for function `func`: `#~ fp FUNC OPTIONS` lines (read
/// by this tool only; the type checker ignores them), in the options' syntax (`--fp-in`,
/// `--fp-out`, `--fp-array`, `--fp-aout`, `--fp-trip`, `--fp32`). An option the
/// command line leaves out is taken from the contract; one it gives must agree with it (a
/// conflict is an error). Returns the contract's options, for the report.
pub fn contract(a: &mut ApproxArgs, src: &str, func: &str) -> Result<Vec<String>, String> {
    let mut toks: Vec<String> = Vec::new();
    for line in src.lines() {
        let Some(rest) = line.trim_start().strip_prefix("#~ fp ") else {
            continue;
        };
        let mut it = rest.split_whitespace();
        if it.next() == Some(func) {
            if it.clone().next().is_none() {
                return Err("empty FP contract".into());
            }
            toks.extend(it.map(str::to_owned));
        }
    }
    if toks.is_empty() {
        if a.contract_file.is_some() {
            return Err("empty FP contract".into());
        }
        output_tolerances(&a.outs, a.fp32)?;
        return Ok(toks);
    }
    // Parse the source in isolation. A CLI argument may repeat a declaration
    // but must never add a conjunct to the original input predicate.
    let cli = a.clone();
    let mut declared = ApproxArgs::default();
    let fp32 = toks.iter().any(|t| {
        t == "--fp32"
            || t.split_once(':')
                .is_some_and(|(_, ty)| ty.starts_with("f32["))
    });
    if fp32
        && toks.iter().any(|t| {
            t.split_once(':')
                .is_some_and(|(_, ty)| ty.starts_with("f64["))
        })
    {
        return Err("mixed f32/f64 contract precision is unsupported".into());
    }
    let cli_outs = output_tolerances(&a.outs, fp32)?;
    let mut contract_outs = std::collections::HashSet::new();
    let mut needs_eps = false;
    let mut i = 0;
    let conflict = |k: &str, cli: &str, c: &str| {
        format!("{k} {cli} conflicts with the contract's {k} {c} (#~ fp {func})")
    };
    while i < toks.len() {
        let k = toks[i].as_str();
        // an FP refinement type: `sJ:f32[LO,HI]` (an input), `ρ:f32[LO,HI]` (the elements of the
        // signature's region ρ, an array read by the loop)
        if let Some((name, ty)) = k
            .split_once(':')
            .filter(|(_, t)| t.starts_with("f32[") || t.starts_with("f64["))
        {
            let iv = ty[4..]
                .strip_suffix(']')
                .and_then(|x| x.split_once(','))
                .ok_or(format!("#~ fp {func}: {k}: f32[LO,HI] expected"))?;
            let (lo, hi) = (iv.0.trim(), iv.1.trim());
            if ty.starts_with("f32") {
                a.fp32 = true;
            }
            let is_vreg = name.len() > 1
                && (name.starts_with('s') || name.starts_with('d'))
                && name[1..].parse::<u8>().is_ok();
            let (k2, v) = if is_vreg {
                ("--fp-in", format!("{name}:{lo}..{hi}"))
            } else {
                let r = crate::checker::sigpre::region_reg_asm(src, Some(func), name).ok_or(
                    format!("#~ fp {func}: {name} is no borrowed region bound to an in register"),
                )?;
                ("--fp-array", format!("x{r}:{lo}..{hi}"))
            };
            toks[i] = k2.to_string();
            toks.insert(i + 1, v);
            continue;
        }
        if k == "--fp32" {
            a.fp32 = true;
            i += 1;
            continue;
        }
        let v = toks
            .get(i + 1)
            .ok_or(format!("#~ fp {func}: {k} needs a value"))?
            .clone();
        match k {
            "--fp-out" => {
                let (operand, tol) = output_tolerance(&v, fp32)?;
                if !contract_outs.insert(operand.clone()) {
                    return Err(format!("--fp-out {v}: duplicate contract output"));
                }
                match cli_outs.get(&operand) {
                    Some((text, cli_tol)) if *cli_tol != tol => return Err(conflict(k, text, &v)),
                    Some(_) => {}
                    None => {}
                }
                needs_eps |= tol.is_none();
                declared.outs.push(v);
            }
            "--approx" if declared.eps.is_empty() => declared.eps = v,
            "--approx-rel" if declared.rel.is_none() => declared.rel = Some(v),
            "--fp-trip-multiple" if declared.trip_mul.is_none() => {
                declared.trip_mul = Some(v.parse().map_err(|_| "invalid trip multiple")?);
            }
            "--outs" if declared.exact_outputs.is_none() => {
                let mut regs = Vec::new();
                if v != "none" {
                    for reg in v.split(',') {
                        let index = xreg(reg)? as u8;
                        if regs.contains(&index) {
                            return Err(format!("duplicate exact output {reg}"));
                        }
                        regs.push(index);
                    }
                }
                declared.exact_outputs = Some(regs);
            }
            "--fp-in" => declared.ins.push(v),
            "--fp-array" => declared.arrays.push(v),
            "--fp-near" => declared.near.push(v),
            "--fp-elem" => {
                return Err("fixed FP contracts require explicit --fp-array bases".into());
            }
            "--fp-trip" if !v.contains(':') => {
                return Err("fixed FP contracts require an explicit trip register".into());
            }
            "--fp-aout" | "--fp-trip" => {
                let slot = if k == "--fp-aout" {
                    &mut declared.aout
                } else {
                    &mut declared.trip
                };
                match slot {
                    Some(x) if *x != v => return Err(conflict(k, x, &v)),
                    Some(_) => {}
                    None => *slot = Some(v),
                }
            }
            _ => return Err(format!("#~ fp {func}: unknown option {k}")),
        }
        i += 2;
    }
    if cli.fp32 && !fp32
        || cli
            .trip_mul
            .is_some_and(|m| m != declared.trip_mul.unwrap_or(1))
    {
        return Err(format!(
            "precision or trip multiple conflicts with #~ fp {func}"
        ));
    }
    for (k, given, fixed) in [
        ("--fp-elem", &cli.elem, &declared.elem),
        ("--fp-trip", &cli.trip, &declared.trip),
        ("--fp-aout", &cli.aout, &declared.aout),
    ] {
        if let Some(v) = given
            && given != fixed
        {
            return Err(conflict(k, v, fixed.as_deref().unwrap_or("<absent>")));
        }
    }
    for (k, given, fixed) in [
        ("--fp-in", &cli.ins, &declared.ins),
        ("--fp-array", &cli.arrays, &declared.arrays),
        ("--fp-near", &cli.near, &declared.near),
    ] {
        let keys = |args: &[String]| {
            let mut map = std::collections::HashMap::new();
            for arg in args {
                let (name, value) = arg
                    .rsplit_once(':')
                    .ok_or(format!("{k} {arg}: missing bound"))?;
                let key = match k {
                    "--fp-array" => (OutputOperand::Lane(xreg(name)?, 0), None),
                    "--fp-near" => {
                        let (l, r) = name.split_once(':').ok_or("--fp-near needs two inputs")?;
                        (input_key(l, fp32)?, Some(input_key(r, fp32)?))
                    }
                    _ => (input_key(name, fp32)?, None),
                };
                if map.insert(key, value.to_owned()).is_some() {
                    return Err(format!("{k} {arg}: duplicate input"));
                }
            }
            Ok::<_, String>(map)
        };
        let expected = keys(fixed)?;
        for (key, value) in keys(given)? {
            if expected.get(&key) != Some(&value) {
                return Err(conflict(k, &given.join(" "), &fixed.join(" ")));
            }
        }
    }
    for (operand, (text, _)) in cli_outs {
        if !contract_outs.contains(&operand) {
            return Err(format!(
                "--fp-out {text}: output not declared by #~ fp {func}"
            ));
        }
    }
    if declared.exact_outputs.is_none() {
        return Err("fixed FP contracts must declare --outs x0,... or --outs none".into());
    }
    if declared.eps.is_empty() {
        if needs_eps || declared.aout.is_some() {
            return Err(format!(
                "#~ fp {func}: declare --approx for outputs using the default tolerance"
            ));
        }
        declared.eps = "0".into();
    }
    let same = |left: &str, right: &str| -> Result<bool, String> {
        rat(left)?;
        rat(right)?;
        Ok(compare_rationals(&rational_value(left)?, &rational_value(right)?).is_eq())
    };
    if !cli.eps.is_empty() && !same(&cli.eps, &declared.eps)? {
        return Err(conflict("--approx", &cli.eps, &declared.eps));
    }
    if let Some(r) = &cli.rel {
        let expected = declared.rel.as_deref().unwrap_or("0");
        if !same(r, expected)? {
            return Err(conflict("--approx-rel", r, expected));
        }
    }
    // Construct the claim from the original alone. Only search controls cross
    // this boundary, even if the CLI repeats an equivalent spelling.
    *a = ApproxArgs {
        fp32,
        acc: cli.acc,
        lanes: cli.lanes,
        unroll: cli.unroll,
        bound: cli.bound,
        require_same_inputs: cli.require_same_inputs,
        contract_file: cli.contract_file,
        witness: cli.witness,
        ..declared
    };
    Ok(toks)
}

/// A tolerance's absolute and relative parts, as Lean rationals.
type TolText = (String, String);

/// An output and its own tolerance (`OUT@ABS[,REL]`).
fn out_tol(x: &str) -> Result<(&str, Option<TolText>), String> {
    match x.split_once('@') {
        None => Ok((x, None)),
        Some((o, t)) => {
            let (a, r) = t.split_once(',').unwrap_or((t, "0"));
            Ok((o, Some((rat(a)?, rat(r)?))))
        }
    }
}

/// What the options leave out, from the loop's instructions (`approx_shape`, not trusted): the
/// trip-count register (`--fp-trip N`), the arrays (`--fp-elem B` without `--fp-array`: the
/// bases of the floating-point loads on either side, each element bounded by `B`), and for a
/// reduction the accumulator's register and lanes. Returns what was inferred.
pub fn fill(a: &mut ApproxArgs, l: &Side, r: &Side) -> Result<Map<String, Value>, String> {
    let mut inf = Map::new();
    let Some(t) = a.trip.clone() else {
        if a.elem.is_some() {
            return Err("--fp-elem needs --fp-trip".into());
        }
        return Ok(inf);
    };
    iter_counter(a, r, &mut inf)?;
    // the left loop counting down a copy of the trip count (`mov w8, w1; ... subs w8, w8, #1`)
    if let (Some(sl), Some((rn, _))) = (
        super::approx_shape::shape(l),
        t.split_once(':')
            .and_then(|(r, n)| Some((r.trim().strip_prefix('x')?.parse::<u32>().ok()?, n))),
    ) {
        if let Some(c) = sl.counter {
            if u32::from(c) != rn && sl.step == Some(1) {
                a.ctr_l = Some(u32::from(c));
                inf.insert("left_counter".into(), json!(format!("x{c}")));
            }
        }
    }
    // every loop of each side (an `-O3` main loop and its remainder): reported, not yet checked
    let loops = |side: &Side| {
        Value::Array(
            super::approx_shape::shapes(side)
                .iter()
                .map(|s| {
                    serde_json::json!({
                        "head": format!("{:#x}", s.head),
                        "tail": format!("{:#x}", s.tail),
                        "step": s.step,
                        "accs": s.accs.iter().map(|a| format!("v{}:{}", a.0, a.1)).collect::<Vec<_>>(),
                    })
                })
                .collect(),
        )
    };
    inf.insert(
        "loops".into(),
        serde_json::json!({"left": loops(l), "right": loops(r)}),
    );
    let need_trip = !t.contains(':');
    let need_arrays = a.elem.is_some() && a.arrays.is_empty();
    let need_acc = a.aout.is_none() && a.acc.is_none() && a.lanes.is_none();
    if !(need_trip || need_arrays || need_acc) {
        return Ok(inf);
    }
    let (Some(sl), Some(sr)) = (super::approx_shape::shape(l), super::approx_shape::shape(r))
    else {
        return Err("--fp-trip: no loop found on both sides".into());
    };
    if need_trip {
        let c = sl
            .counter
            .ok_or("--fp-trip N: no counter (subs xN, xN, #k) in the loop; give xR:N")?;
        a.trip = Some(format!("x{c}:{}", t.trim()));
        inf.insert("trip".into(), json!(format!("x{c}")));
    }
    if need_arrays {
        let b = a.elem.clone().unwrap_or_default();
        let bases = &sl.arrays;
        if bases.is_empty() {
            return Err("--fp-elem: the loop loads no floats".into());
        }
        a.arrays = bases.iter().map(|x| format!("x{x}:{b}")).collect();
        inf.insert(
            "arrays".into(),
            json!(bases.iter().map(|x| format!("x{x}")).collect::<Vec<_>>()),
        );
    }
    if need_acc {
        if let (Some((jl, ll)), Some((jr, lr))) = (sl.acc, sr.acc) {
            if jl != jr {
                return Err(format!(
                    "the accumulators are v{jl} and v{jr}; give --fp-acc"
                ));
            }
            a.acc = Some(jl as u32);
            if (ll, lr) != (1, 1) {
                a.lanes = Some(format!("{ll}:{lr}"));
            }
            inf.insert("acc".into(), json!(jl));
            inf.insert("lanes".into(), json!(format!("{ll}:{lr}")));
        }
    }
    iter_counter(a, r, &mut inf)?;
    Ok(inf)
}

/// The right loop's counter when it counts iterations, not elements (`subs xN, xN, #1`): an
/// unrolled loop (`--fp-unroll`), or a vector loop counting `n >> 2` (ARM_MATH_NEON). A hint.
fn iter_counter(a: &mut ApproxArgs, r: &Side, inf: &mut Map<String, Value>) -> Result<(), String> {
    // an unrolled right loop: its counter (the iterations, not the elements); also a vector loop
    // counting its iterations (`subs w9, w9, #1` against `n >> 2`, ARM_MATH_NEON)
    let (ll, lr) = lanes(a).unwrap_or((1, 1));
    if (lr > ll || a.unroll.unwrap_or(1) > 1) && !a.two_entry {
        if let Some(sr) = super::approx_shape::shape(r) {
            if sr.second_entry {
                a.two_entry = true;
                inf.insert("remainder_second_entry".into(), json!(true));
            }
        }
    }
    if a.ctr_r.is_none() && (a.unroll.unwrap_or(1) > 1 || lr > ll) {
        let sr = super::approx_shape::shape(r);
        match sr.as_ref().map(|s| (s.counter, s.step)) {
            Some((Some(c), Some(1))) => {
                a.ctr_r = Some(c);
                inf.insert("iteration_counter".into(), json!(format!("x{c}")));
            }
            // an unrolled loop counting its elements (`subs x14, x14, #8`, clang -O3), a scalar
            // remainder after it: the counter bound as a vector loop's
            Some((Some(_), Some(st))) if u64::from(a.unroll.unwrap_or(1) * lr) == st => {}
            _ if a.unroll.unwrap_or(1) > 1 => {
                return Err("--fp-unroll: no counter (subs xN, xN, #1) in the right loop".into());
            }
            _ => {}
        }
    }
    Ok(())
}

/// The accumulator lanes on each side (`L:R`), each 1 or 2.
fn lanes(a: &ApproxArgs) -> Result<(u32, u32), String> {
    let Some(t) = &a.lanes else { return Ok((1, 1)) };
    let (l, r) = t
        .split_once(':')
        .ok_or(format!("--fp-lanes {t}: L:R expected"))?;
    let p = |x: &str| {
        x.trim()
            .parse::<u32>()
            .ok()
            .filter(|&k| k == 1 || k == 2 || (k == 4 && a.fp32) || (k == 8 && a.fp32))
            .ok_or(format!(
                "--fp-lanes {t}: 1 or 2 lanes per side (4 with --fp32: a .4s register; 8: two)"
            ))
    };
    let (l, r) = (p(l)?, p(r)?);
    if l != 1 && r != 1 {
        return Err(format!("--fp-lanes {t}: one side has one lane"));
    }
    Ok((l, r))
}

fn approx_theorem(total: bool) -> &'static str {
    if total {
        "RelCheck.total_approx"
    } else {
        "RelCheck.approx_equiv"
    }
}

/// A non-negative rational as a Lean `Rat` term: `N`, `N/M`, a decimal (`0.25`, `1e-9`), or a power
/// of two (`2^-30`, `2**-30`).
pub fn rat(text: &str) -> Result<String, String> {
    let t = text.trim();
    let bad = || format!("{text}: a non-negative number expected (N, N/M, 1.5e-9, 2^-30)");
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    if let Some(e) = t.strip_prefix("2^").or_else(|| t.strip_prefix("2**")) {
        let k: i64 = e.parse().map_err(|_| bad())?;
        return Ok(format!("((2 : Rat) ^ ({k} : Int))"));
    }
    if let Some((n, d)) = t.split_once('/') {
        if digits(n) && digits(d) && d.bytes().any(|b| b != b'0') {
            return Ok(format!("(({n} : Rat) / {d})"));
        }
        return Err(bad());
    }
    let (mant, exp) = match t.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i64>().map_err(|_| bad())?),
        None => (t, 0),
    };
    let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
    if !(digits(ip) || ip.is_empty())
        || !(digits(fp) || fp.is_empty())
        || (ip.is_empty() && fp.is_empty())
    {
        return Err(bad());
    }
    let num = format!("{ip}{fp}");
    let num = num.trim_start_matches('0');
    let num = if num.is_empty() { "0" } else { num };
    let e = exp.checked_sub(fp.len() as i64).ok_or_else(bad)?;
    Ok(if e >= 0 {
        format!("(({num} : Rat) * 10 ^ {e})")
    } else {
        format!("(({num} : Rat) / 10 ^ {})", e.unsigned_abs())
    })
}

/// A rational that may be negative (`-N`, `-2^-3`, …), as a Lean `Rat` term.
pub fn srat(text: &str) -> Result<String, String> {
    match text.trim().strip_prefix('-') {
        Some(r) => Ok(format!("(-{})", rat(r)?)),
        None => rat(text),
    }
}

type ExactRat = (num_bigint::BigInt, num_bigint::BigInt);

fn compare_rationals(left: &ExactRat, right: &ExactRat) -> std::cmp::Ordering {
    (&left.0 * &right.1).cmp(&(&right.0 * &left.1))
}

/// Parse a validated bound for exact comparison by cross multiplication.
fn rational_value(text: &str) -> Result<ExactRat, String> {
    use num_bigint::BigInt;

    let t = text.trim();
    let (sign, t) = t.strip_prefix('-').map_or((1, t), |t| (-1, t.trim()));
    let bad = || format!("{text}: invalid rational or exponent out of range");
    let integer = |n: &str| n.parse::<BigInt>().map_err(|_| bad());
    let scale = |n: BigInt, radix: u32, exponent: i64| {
        // Bound the allocation made for powers of two and ten from command-line input.
        let power = u32::try_from(exponent.unsigned_abs())
            .ok()
            .filter(|&power| power <= 100_000)
            .ok_or_else(bad)?;
        let factor = BigInt::from(radix).pow(power);
        Ok::<_, String>(if exponent < 0 {
            (sign * n, factor)
        } else {
            (sign * n * factor, BigInt::from(1))
        })
    };
    if let Some(e) = t.strip_prefix("2^").or_else(|| t.strip_prefix("2**")) {
        return scale(BigInt::from(1), 2, e.parse().map_err(|_| bad())?);
    }
    if let Some((n, d)) = t.split_once('/') {
        return Ok((sign * integer(n)?, integer(d)?));
    }
    let (mant, exp) = match t.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i64>().map_err(|_| bad())?),
        None => (t, 0),
    };
    let (ip, fp) = mant.split_once('.').unwrap_or((mant, ""));
    let exponent = exp.checked_sub(fp.len() as i64).ok_or_else(bad)?;
    scale(integer(&format!("{ip}{fp}"))?, 10, exponent)
}

// Signed magnitude encodings ordered by value, with both zeros mapped to 0.
// Decode directly to rationals so even subnormal endpoints never round.
fn finite_limit(fp32: bool) -> i64 {
    if fp32 { 0x7f7fffff } else { 0x7fefffffffffffff }
}

fn finite_value(bits: i64, fp32: bool) -> ExactRat {
    use num_bigint::BigInt;
    let (width, bias) = if fp32 { (23u32, 127) } else { (52, 1023) };
    let magnitude = bits.abs();
    let exponent = (magnitude >> width) as i32;
    let hidden = 1i64 << width;
    let mantissa = (magnitude & (hidden - 1)) + if exponent == 0 { 0 } else { hidden };
    let scale = exponent.max(1) - bias - width as i32;
    (
        BigInt::from(bits.signum() * mantissa) << scale.max(0) as usize,
        BigInt::from(1) << (-scale).max(0) as usize,
    )
}

fn least_finite(lo: &ExactRat, hi: &ExactRat, fp32: bool) -> Result<ExactRat, String> {
    let mut right = finite_limit(fp32);
    let mut left = -right;
    while left < right {
        let mid = left + ((right as i128 - left as i128) / 2) as i64;
        if compare_rationals(&finite_value(mid, fp32), lo).is_lt() {
            left = mid + 1;
        } else {
            right = mid;
        }
    }
    let value = finite_value(left, fp32);
    if compare_rationals(&value, lo).is_lt() || compare_rationals(&value, hi).is_gt() {
        return Err(format!(
            "no finite binary{} value satisfies the input constraints",
            if fp32 { 32 } else { 64 }
        ));
    }
    Ok(value)
}

type Domains = std::collections::HashMap<OutputOperand, (ExactRat, ExactRat)>;

// Each gap gives two lower bounds x >= y - delta. Start at the smallest
// possible values and propagate along simple paths. Since delta >= 0 and
// each source is representable, traversing a cycle cannot raise a bound.
fn validate_gaps(
    mut domains: Domains,
    gaps: &[(OutputOperand, OutputOperand, ExactRat)],
    fp32: bool,
) -> Result<(), String> {
    if gaps.is_empty() {
        return Ok(());
    }
    for (x, y, _) in gaps {
        for key in [x, y] {
            domains.entry(key.clone()).or_insert_with(|| {
                let limit = finite_limit(fp32);
                (finite_value(-limit, fp32), finite_value(limit, fp32))
            });
        }
    }
    for (lo, hi) in domains.values_mut() {
        *lo = least_finite(lo, hi, fp32)?;
    }
    for _ in 0..domains.len() {
        let mut changed = false;
        for (x, y, (n, d)) in gaps {
            for (src, dst) in [(x, y), (y, x)] {
                let (a, b) = &domains[src].0;
                let bound = (a * d - n * b, b * d);
                let (lo, hi) = domains.get_mut(dst).unwrap();
                if compare_rationals(lo, &bound).is_lt() {
                    *lo = least_finite(&bound, hi, fp32).map_err(|e| format!("--fp-near: {e}"))?;
                    changed = true;
                }
            }
        }
        if !changed {
            return Ok(());
        }
    }
    Err("could not establish consistent FP input gaps".into())
}

/// An input's range as a Lean `Range`: `BOUND` (`[-BOUND, BOUND]`) or `LO..HI`.
pub fn range(text: &str) -> Result<String, String> {
    match text.split_once("..") {
        Some((lo, hi)) => {
            let (l, h) = (srat(lo)?, srat(hi)?);
            if compare_rationals(&rational_value(lo)?, &rational_value(hi)?).is_gt() {
                return Err(format!("{text}: an empty range (LO > HI)"));
            }
            least_finite(&rational_value(lo)?, &rational_value(hi)?, false)?;
            Ok(format!("⟨{l}, {h}⟩"))
        }
        None => {
            let b = rat(text)?;
            Ok(format!("⟨-{b}, {b}⟩"))
        }
    }
}

/// Reject an empty intersection of the declared ranges for one operand.
fn add_range<K: Eq + std::hash::Hash>(
    ranges: &mut std::collections::HashMap<K, (ExactRat, ExactRat)>,
    fp32: bool,
    operand: K,
    text: &str,
) -> Result<(), String> {
    use std::collections::hash_map::Entry;

    let (lo, hi) = if let Some((lo, hi)) = text.split_once("..") {
        (rational_value(lo)?, rational_value(hi)?)
    } else {
        let (n, d) = rational_value(text)?;
        ((-n.clone(), d.clone()), (n, d))
    };
    match ranges.entry(operand) {
        Entry::Vacant(entry) => {
            least_finite(&lo, &hi, fp32)?;
            entry.insert((lo, hi));
        }
        Entry::Occupied(mut entry) => {
            let (lower, upper) = entry.get_mut();
            if compare_rationals(&lo, lower).is_gt() {
                *lower = lo;
            }
            if compare_rationals(&hi, upper).is_lt() {
                *upper = hi;
            }
            if least_finite(lower, upper, fp32).is_err() {
                return Err(format!(
                    "{text}: contradictory ranges for one floating-point input"
                ));
            }
        }
    }
    Ok(())
}

/// `n / d` for decimal naturals of any length (their leading digits and their lengths).
fn ratio_f64(n: &str, d: &str) -> Option<f64> {
    let (n, d) = (n.trim(), d.trim());
    if n.is_empty() || d.is_empty() || !(n.bytes().chain(d.bytes()).all(|b| b.is_ascii_digit())) {
        return None;
    }
    let lead = |x: &str| -> (f64, i32) {
        let k = x.len().min(17);
        (x[..k].parse::<f64>().unwrap_or(0.0), (x.len() - k) as i32)
    };
    let ((a, ea), (b, eb)) = (lead(n), lead(d));
    (b != 0.0).then(|| a / b * 10f64.powi(ea - eb))
}

fn addr_term(text: &str) -> Result<crate::certificate::T, String> {
    crate::certificate::parse_expr(
        text,
        &std::collections::BTreeMap::new(),
        nocompiler_typed::target::Target::Aarch64,
    )
    .map_err(|e| format!("{text}: {e}"))
}

fn addr(text: &str) -> Result<String, String> {
    Ok(crate::certificate::lean(&addr_term(text)?))
}

/// An input term: `dJ`/`sJ` (`var (vS J 0)`, the lane the scalar operations read), or `[ADDR]`
/// (a load of 8 bytes, 4 with `--fp32`).
fn input(text: &str, fp32: bool) -> Result<String, String> {
    let t = text.trim();
    if let Some(a) = t.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
        let op = if fp32 { ".lwu" } else { ".ld" };
        return Ok(format!("(Tm.ld {op} (.mvar 0) {})", addr(a)?));
    }
    // `vJ.I` (binary64): lane I of vJ, a slot of its own
    if let Some((j, i)) = vlane(t).filter(|&(_, i)| !fp32 && i < 2) {
        return Ok(format!("(Tm.var {})", 64 + 17 * j + 1 + i));
    }
    let lane = t
        .strip_prefix('d')
        .filter(|_| !fp32)
        .or_else(|| t.strip_prefix('s').filter(|_| fp32))
        .and_then(|j| j.parse::<u32>().ok())
        .filter(|&j| j < 32)
        .ok_or(format!(
            "--fp-in {text}: d0..d31, vJ.0/vJ.1 (s0..s31 with --fp32) or [ADDR] expected"
        ))?;
    // the whole lane: the scalar operations read 64 bits and a binary32 one takes the low 32
    Ok(format!("(Tm.var {})", 64 + 17 * lane + 1))
}

/// `vJ.I`: register J < 32, lane I.
fn vlane(text: &str) -> Option<(u32, u32)> {
    let (j, i) = text.trim().strip_prefix('v')?.split_once('.')?;
    let (j, i) = (j.parse::<u32>().ok()?, i.parse::<u32>().ok()?);
    (j < 32).then_some((j, i))
}

/// A register output `(J, I)`: `dJ` (`sJ` with `--fp32`) is lane 0 of vJ, `vJ.I` lane I (of 2
/// binary64 lanes, 4 binary32 ones).
fn vreg_out(text: &str, fp32: bool) -> Option<(u32, u32)> {
    let t = text.trim();
    if let Some((j, i)) = vlane(t) {
        return (i < if fp32 { 4 } else { 2 }).then_some((j, i));
    }
    t.strip_prefix(if fp32 { 's' } else { 'd' })
        .and_then(|j| j.parse::<u32>().ok())
        .filter(|&j| j < 32)
        .map(|j| (j, 0))
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum OutputOperand {
    Lane(u32, u32),
    Memory(crate::symbolic::term::P),
}

fn input_key(text: &str, fp32: bool) -> Result<OutputOperand, String> {
    input(text, fp32)?;
    let t = text.trim();
    let name = t
        .strip_prefix('[')
        .and_then(|r| r.strip_suffix(']'))
        .unwrap_or(t);
    Ok(output_tolerance(name, fp32)?.0)
}

fn output_tolerance(text: &str, fp32: bool) -> Result<(OutputOperand, Option<TolText>), String> {
    let (operand, tol) = out_tol(text)?;
    let operand = match vreg_out(operand, fp32) {
        Some((reg, lane)) => OutputOperand::Lane(reg, lane),
        None => {
            let term = crate::search::of_t(&addr_term(operand)?)
                .ok_or_else(|| format!("--fp-out {text}: unsupported address"))?;
            OutputOperand::Memory(crate::symbolic::arithmetic::norm::norm(&term))
        }
    };
    Ok((operand, tol))
}

type OutputTolerances<'a> = std::collections::HashMap<OutputOperand, (&'a str, Option<TolText>)>;

fn output_tolerances(outs: &[String], fp32: bool) -> Result<OutputTolerances<'_>, String> {
    let mut result = OutputTolerances::new();
    for text in outs {
        let (operand, tol) = output_tolerance(text, fp32)?;
        if result.insert(operand, (text, tol)).is_some() {
            return Err(format!("--fp-out {text}: duplicate output operand"));
        }
    }
    Ok(result)
}

/// A general register `xR` (R < 31) as `var R`.
fn xreg(text: &str) -> Result<u32, String> {
    text.trim()
        .strip_prefix('x')
        .and_then(|r| r.parse::<u32>().ok())
        .filter(|&r| r < 31)
        .ok_or(format!("{text}: x0..x30 expected"))
}

/// The multiple the trip count is assumed to be (`--fp-trip-multiple`, a power of two; 1 if not
/// given). Never taken from the hints: lanes that need it make the check reject.
fn trip_mul(a: &ApproxArgs) -> Result<u64, String> {
    match a.trip_mul {
        None => Ok(1),
        Some(k) if k.is_power_of_two() => Ok(k),
        Some(k) => Err(format!("--fp-trip-multiple {k}: a power of two expected")),
    }
}

/// The loop's specification (`ALoopSpec`), if a loop is declared: the trip count's register and
/// bound, the arrays, and the multiple the trip count is assumed to be (the elements per
/// iteration of the side with more lanes).
pub fn loop_spec(a: &ApproxArgs) -> Result<Option<String>, String> {
    let Some(t) = &a.trip else {
        if !a.arrays.is_empty() || a.acc.is_some() || a.lanes.is_some() || a.aout.is_some() {
            return Err("--fp-array/--fp-acc/--fp-lanes/--fp-aout need --fp-trip".into());
        }
        return Ok(None);
    };
    let (r, n) = t
        .rsplit_once(':')
        .ok_or(format!("--fp-trip {t}: xR:N expected"))?;
    let n: u64 = n
        .trim()
        .parse()
        .map_err(|_| format!("--fp-trip {t}: N a natural number"))?;
    let mut ranges = std::collections::HashMap::new();
    let arrs = a
        .arrays
        .iter()
        .map(|x| {
            // `xR:B` (`[-B, B]`) or `xR:LO..HI` (an FP refinement type's interval)
            let (b, bound) = x
                .split_once(':')
                .ok_or(format!("--fp-array {x}: xR:BOUND or xR:LO..HI expected"))?;
            let (reg, term) = (xreg(b)?, range(bound)?);
            add_range(&mut ranges, a.fp32, reg, bound)?;
            Ok(format!("(Tm.var {reg}, {term})"))
        })
        .collect::<Result<Vec<_>, String>>()?;
    lanes(a)?;
    Ok(Some(format!(
        "{{ N := {n}, n := Tm.var {}, arrs := [{}], mul := {} }}",
        xreg(r)?,
        arrs.join(", "),
        trip_mul(a)?
    )))
}

/// The `LoopReq` term (how the accumulators are found), if a loop is declared.
pub fn loop_req(a: &ApproxArgs) -> Result<Option<String>, String> {
    if a.trip.is_none() {
        return Ok(None);
    }
    let acc = a.acc.unwrap_or(0);
    if acc >= 32 {
        return Err("--fp-acc: 0..31 expected".into());
    }
    let (ll, lr) = lanes(a)?;
    let k = a.unroll.unwrap_or(1);
    if !(1..=16).contains(&k) {
        return Err("--fp-unroll: 1..16 expected".into());
    }
    Ok(Some(format!(
        "{{ acc := {acc}, lanesL := {ll}, lanesR := {lr}, unroll := {k}, ctrR := {}, twoEntry := {}, ctrL := {} }}",
        a.ctr_r.map_or("none".to_string(), |c| format!("some {c}")),
        a.two_entry,
        a.ctr_l.map_or("none".to_string(), |c| format!("some {c}"))
    )))
}

/// The `ASpec` term.
// A byte cannot be treated as an independent choice in two different
// floating-point words. Normalize each address modulo the machine word size,
// including unaligned accesses and the high bytes of a wrapping load.
fn check_input_bytes(a: &ApproxArgs) -> Result<(), String> {
    use crate::symbolic::{
        arithmetic::norm::norm,
        term::{ROp, lit, rop},
    };
    let mut bytes = std::collections::HashMap::new();
    let width = if a.fp32 { 4 } else { 8 };
    let mut occupy = |key: OutputOperand| -> Result<(), String> {
        let OutputOperand::Memory(base) = key else {
            return Ok(());
        };
        for i in 0..width {
            let byte = norm(&rop(ROp::Add, &base, &lit(i)));
            if bytes
                .insert(byte, base.clone())
                .is_some_and(|old| old != base)
            {
                return Err("overlapping FP input words require a joint memory witness".into());
            }
        }
        Ok(())
    };
    for x in &a.ins {
        if let Some((t, _)) = x.rsplit_once(':') {
            occupy(input_key(t, a.fp32)?)?;
        }
    }
    for x in &a.near {
        if let [l, r, _] = x.split(':').collect::<Vec<_>>().as_slice() {
            occupy(input_key(l, a.fp32)?)?;
            occupy(input_key(r, a.fp32)?)?;
        }
    }
    Ok(())
}

pub fn spec(a: &ApproxArgs) -> Result<String, String> {
    if a.aout.is_some() && a.rel.is_some() {
        return Err("--approx-rel is unsupported for --fp-aout".into());
    }
    if a.witness.is_none() {
        check_input_bytes(a)?;
    }
    if a.outs.is_empty() && a.aout.is_none() {
        return Err("--approx: give the outputs with --fp-out ADDR (or --fp-aout xR)".into());
    }
    let mut ranges = std::collections::HashMap::new();
    let rng = a
        .ins
        .iter()
        .map(|x| {
            let (t, b) = x
                .rsplit_once(':')
                .ok_or(format!("--fp-in {x}: TERM:BOUND or TERM:LO..HI expected"))?;
            let (operand, term) = (input(t, a.fp32)?, range(b)?);
            add_range(&mut ranges, a.fp32, input_key(t, a.fp32)?, b)?;
            Ok(format!("({operand}, {term})"))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut gaps = Vec::new();
    let prox = a
        .near
        .iter()
        .map(|x| {
            let p: Vec<&str> = x.split(':').collect();
            match p.as_slice() {
                [l, r, d] => {
                    rat(d)?;
                    gaps.push((
                        input_key(l, a.fp32)?,
                        input_key(r, a.fp32)?,
                        rational_value(d)?,
                    ));
                    Ok(format!(
                        "({}, {}, {})",
                        input(l, a.fp32)?,
                        input(r, a.fp32)?,
                        rat(d).map_err(|e| format!("--fp-near {e}"))?
                    ))
                }
                _ => Err(format!("--fp-near {x}: A:B:DELTA expected")),
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    validate_gaps(ranges, &gaps, a.fp32)?;
    let prox = if prox.is_empty() {
        String::new()
    } else {
        format!(", prox := [{}]", prox.join(", "))
    };
    // `dJ`/`sJ`/`vJ.I`: a register output (a vector register's lane); else an address
    let mut outs = Vec::new();
    let mut vouts = Vec::new();
    let mut tols = Vec::new();
    let mut vtols = Vec::new();
    output_tolerances(&a.outs, a.fp32)?;
    for text in &a.outs {
        let (operand, tol) = output_tolerance(text, a.fp32)?;
        match operand {
            OutputOperand::Lane(j, i) => {
                vouts.push(format!("({j}, {i})"));
                if let Some((ab, r)) = tol {
                    vtols.push(format!("(({j}, {i}), {ab}, {r})"));
                }
            }
            OutputOperand::Memory(_) => {
                let (operand, _) = out_tol(text)?;
                let t = addr(operand)?;
                if let Some((ab, r)) = tol {
                    tols.push(format!("({t}, {ab}, {r})"));
                }
                outs.push(t);
            }
        }
    }
    let rel = match &a.rel {
        Some(r) => format!(
            ", rel := {}",
            rat(r).map_err(|e| format!("--approx-rel {e}"))?
        ),
        None => String::new(),
    };
    let lp = match loop_spec(a)? {
        Some(l) => format!(", loop := some {l}"),
        None => String::new(),
    };
    let ao = match &a.aout {
        Some(x) => format!(
            ", aout := some (Tm.var {})",
            xreg(x).map_err(|e| format!("--fp-aout {e}"))?
        ),
        None => String::new(),
    };
    Ok(format!(
        "{{ dbl := {}, rng := [{}], outs := [{}], eps := {}{lp}, vouts := [{}]{ao}{rel}, tols := [{}], vtols := [{}]{prox} }}",
        !a.fp32,
        rng.join(", "),
        outs.join(", "),
        rat(&a.eps)?,
        vouts.join(", "),
        tols.join(", "),
        vtols.join(", ")
    ))
}

/// Concrete raw bits for the *existence* obligation only. The equivalence
/// theorem still quantifies over every state satisfying the original predicate.
#[derive(Clone, Debug, Default, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct Witness {
    valuation: Vec<u64>,
    sp: Option<u64>,
    gpr: Vec<(u8, u64)>,
    simd: Vec<(u8, u64, u64)>,
    bytes: Vec<(u64, u8)>,
    maps: Vec<(u64, u64)>,
}

impl Witness {
    fn lean(&self, a: &ApproxArgs) -> Result<String, String> {
        let mut gpr = self.gpr.clone();
        if let Some((reg, limit)) = a.trip.as_deref().and_then(|t| t.split_once(':')) {
            let reg = xreg(reg)? as u8;
            let limit = limit.parse::<u64>().map_err(|_| "invalid loop limit")?;
            let multiple = trip_mul(a)?;
            if multiple > limit {
                return Err("fixed FP contract admits no positive trip count".into());
            }
            if !gpr.iter().any(|&(r, _)| r == reg) {
                gpr.push((reg, multiple));
            }
        }
        let mut mem = "Arm64.Memory.empty".to_string();
        for (address, len) in &self.maps {
            mem = format!("({mem}.mapZero {address}#64 {len})");
        }
        for (address, byte) in &self.bytes {
            mem = format!("({mem}.write8 {address}#64 {byte}#8)");
        }
        let mut state = format!("({{ pc := eL, mem := {mem} }} : Arm64.State)");
        if let Some(sp) = self.sp {
            state = format!("({state}.writeReg64 .sp {sp}#64)");
        }
        for &(r, v) in &gpr {
            if r >= 31 {
                return Err("expected witness x0..x30".into());
            }
            state = format!("({state}.writeReg64 (.gpr {r}#5) {v}#64)");
        }
        for &(r, lo, hi) in &self.simd {
            if r >= 32 {
                return Err("expected witness v0..v31".into());
            }
            state = format!("({state}.writeVReg128 {r}#5 ({hi}#64 ++ {lo}#64))");
        }
        Ok(state)
    }
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ElfContract {
    original_sha256: String,
    #[serde(default)]
    witness: Witness,
    function: String,
    options: Option<String>,
    spec: Option<FpSpec>,
}

/// Function semantics only. Search hints are intentionally not deserializable here.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct FpSpec {
    precision: String,
    absolute: String,
    relative: Option<String>,
    exact_outputs: Vec<String>,
    #[serde(default)]
    inputs: Vec<String>,
    #[serde(default)]
    outputs: Vec<String>,
    #[serde(default)]
    near: Vec<String>,
    #[serde(default)]
    arrays: Vec<String>,
    array_output: Option<String>,
    trip: Option<String>,
    trip_multiple: Option<u64>,
    stack_disjoint: Option<StackDisjoint>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct StackDisjoint {
    stack_bytes: u64,
    buffers: Vec<StackBuffer>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct StackBuffer {
    register: String,
    bytes: u64,
}

impl StackDisjoint {
    fn predicates(&self) -> Result<Vec<String>, String> {
        if self.stack_bytes == 0 || self.buffers.is_empty() {
            return Err("stack_disjoint requires a nonempty stack and buffers".into());
        }
        let mut pre = vec![addr(&format!("{} <=u sp", self.stack_bytes))?];
        for buffer in &self.buffers {
            let r = xreg(&buffer.register)?;
            let total = self
                .stack_bytes
                .checked_add(buffer.bytes)
                .filter(|_| buffer.bytes > 0)
                .ok_or("invalid stack_disjoint buffer size")?;
            pre.push(addr(&format!(
                "x{r} <=u {}",
                0u64.wrapping_sub(buffer.bytes)
            ))?);
            pre.push(addr(&format!(
                "x{r} - sp <=u {}",
                0u64.wrapping_sub(total)
            ))?);
        }
        Ok(pre)
    }
}

impl FpSpec {
    // Feed the same declaration parser as typed assembly. One JSON value
    // must produce exactly one operand, never additional declarations.
    fn declaration(self) -> Result<String, String> {
        let mut tokens = vec![];
        match self.precision.as_str() {
            "f32" => tokens.push("--fp32".to_owned()),
            "f64" => (),
            _ => return Err("expected f32 or f64 precision".into()),
        }
        let mut add = |key: &str, value: String| -> Result<(), String> {
            if value.is_empty() || value.chars().any(char::is_whitespace) || value.starts_with("--")
            {
                return Err(format!("invalid operand for {key}"));
            }
            tokens.extend([key.to_owned(), value]);
            Ok(())
        };
        add("--approx", self.absolute)?;
        if self
            .exact_outputs
            .iter()
            .any(|r| r == "none" || r.contains(',') || r.is_empty())
        {
            return Err("expected individual GPRs in exact_outputs".into());
        }
        add(
            "--outs",
            if self.exact_outputs.is_empty() {
                "none".into()
            } else {
                self.exact_outputs.join(",")
            },
        )?;
        for (key, value) in [
            ("--approx-rel", self.relative),
            ("--fp-trip", self.trip),
            (
                "--fp-trip-multiple",
                self.trip_multiple.map(|n| n.to_string()),
            ),
            ("--fp-aout", self.array_output),
        ] {
            if let Some(v) = value {
                add(key, v)?;
            }
        }
        for (key, values) in [
            ("--fp-in", self.inputs),
            ("--fp-out", self.outputs),
            ("--fp-array", self.arrays),
            ("--fp-near", self.near),
        ] {
            for value in values {
                add(key, value)?;
            }
        }
        Ok(tokens.join(" "))
    }
}

fn read_contract(
    o: &Opts,
    a: &mut ApproxArgs,
    l: &Side,
    res: &mut Map<String, Value>,
) -> Result<Vec<String>, String> {
    let mut stack_disjoint = Vec::new();
    let src = if let Some(path) = &a.contract_file {
        if !crate::deployment::image::is_elf_pair(&o.left, &o.right)
            || [&o.left, &o.right]
                .iter()
                .any(|s| crate::deployment::image::contains_range(s))
        {
            return Err("--contract needs two named ELF functions".into());
        }
        let data = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let digest = format!("{:x}", Sha256::digest(&data));
        if let Some(pin) = std::env::var_os("NOCOMPILER_CONTRACT_SHA256") {
            if pin.to_str() != Some(&digest) {
                return Err("FP contract does not match NOCOMPILER_CONTRACT_SHA256".into());
            }
            res.insert("contract_digest_matched".into(), json!(true));
        } else if std::env::var_os("NOCOMPILER_AUDIT_HAND").is_some() {
            return Err(
                "independent verification requires trusted NOCOMPILER_CONTRACT_SHA256".into(),
            );
        }
        let c: ElfContract = serde_json::from_slice(&data).map_err(|e| format!("{path}: {e}"))?;
        let options = match (c.spec, c.options) {
            (Some(mut spec), None) => {
                if let Some(stack) = spec.stack_disjoint.take() {
                    stack_disjoint = stack.predicates()?;
                }
                spec.declaration()?
            }
            (None, Some(legacy)) => legacy,
            _ => return Err("expected exactly one of spec or legacy options".into()),
        };
        if c.original_sha256 != l.elf_sha256
            || c.function != l.func
            || c.function.is_empty()
            || c.function.chars().any(char::is_whitespace)
            || options.contains(['\n', '\r'])
        {
            return Err(
                "FP contract does not match original ELF and function or has invalid syntax".into(),
            );
        }
        a.witness = Some(c.witness);
        res.insert("contract_sha256".into(), json!(digest));
        format!("#~ fp {} {}", c.function, options)
    } else if l.src == l.elf {
        String::new()
    } else {
        std::fs::read_to_string(&l.src).map_err(|e| format!("{}: {e}", l.src))?
    };
    let options = contract(a, &src, &l.func)?;
    a.stack_disjoint = stack_disjoint;
    if !options.is_empty() {
        if o.zone.unwrap_or(0) != 0
            || (o.outs.is_some()
                && super::outs(o)? != a.exact_outputs.as_deref().unwrap_or_default())
        {
            return Err("fixed FP contract requires zone zero and matching GPR outputs".into());
        }
        if a.contract_file.is_none() {
            let mut witness = None;
            for line in src
                .lines()
                .filter_map(|l| l.trim().strip_prefix("#~ witness "))
            {
                if let Some((name, bits)) = line.split_once(' ')
                    && name == l.func
                {
                    if witness.is_some() {
                        return Err("duplicate FP witness".into());
                    }
                    witness = Some(serde_json::from_str(bits).map_err(|e| e.to_string())?);
                }
            }
            a.witness = Some(witness.unwrap_or_default());
        }
        if a.contract_file.is_some() && a.trip.as_ref().is_some_and(|v| v.ends_with(":sig")) {
            return Err(
                "ELF contracts require explicit array bases and trip register/bound".into(),
            );
        }
    }
    Ok(options)
}

/// The approximate check: stage 1 runs `checkA` (compiled), stage 2 proves `ApproxEquiv`.
#[allow(clippy::too_many_arguments)]
pub fn run(
    o: &Opts,
    a: &ApproxArgs,
    l: &Side,
    r: &Side,
    outs: &[u8],
    zone: u64,
    tmp: &Path,
    res: &mut Map<String, Value>,
) -> Result<u8, String> {
    // a typed pair: the approximate theorem, and with the signatures a total one
    // (`ApproxSig.lean`, `approx_of_sig`: both finish and meet their signatures; the trip count's
    // bound and multiple come from the left signature, `typedOk`)
    let typed = super::typed(l, r);
    res.insert("approx".into(), json!(true));
    res.insert("typed".into(), json!(typed));
    res.insert("zone".into(), json!(zone));
    let mut filled = a.clone();
    // the left file's floating-point contract (`#~ fp`), merged with the options
    res.insert("optimization_verified".into(), json!(false));
    match read_contract(o, &mut filled, l, res) {
        Ok(c) if !c.is_empty() => {
            res.insert("fp_contract".into(), json!(c.join(" ")));
        }
        Ok(_) => {}
        Err(e) => {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(e));
            return Ok(2);
        }
    }
    let fixed = res.contains_key("fp_contract");
    let (outs, zone) = if fixed {
        (filled.exact_outputs.clone().unwrap_or_default(), 0)
    } else {
        (outs.to_vec(), zone)
    };
    res.insert("zone".into(), json!(zone));
    res.insert(
        "contract_source".into(),
        json!(if filled.contract_file.is_some() {
            "elf-contract"
        } else if fixed {
            "assembly"
        } else {
            "cli"
        }),
    );
    match fill(&mut filled, l, r) {
        Ok(inf) if !inf.is_empty() => {
            res.insert("inferred".into(), Value::Object(inf));
        }
        Ok(_) => {}
        Err(e) => {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(e));
            return Ok(2);
        }
    }
    // `--fp-trip sig` (`xR:sig`): the bound from the left signature's precondition on the
    // register's value, a candidate the Lean check verifies (`typedOk`: the signature entails it)
    let mut trip_from_sig = false;
    if let Some(t) = filled.trip.clone() {
        if let Some(reg) = t.strip_suffix(":sig") {
            let n = if typed {
                std::fs::read_to_string(&l.src).ok().and_then(|src| {
                    crate::checker::sigpre::reg_bound_asm(
                        &src,
                        Some(&l.func),
                        xreg(reg).ok()? as u8,
                    )
                })
            } else {
                None
            };
            let Some(n) = n else {
                res.insert("verdict".into(), json!("cert-error"));
                res.insert(
                    "error".into(),
                    json!(format!(
                        "--fp-trip {t}: no bound on {reg} in the left signature's precondition"
                    )),
                );
                return Ok(2);
            };
            filled.trip = Some(format!("{reg}:{n}"));
            trip_from_sig = true;
            res.insert("trip_from_sig".into(), json!(n));
            // and the multiple (`where 4 | n`), unless given
            if filled.trip_mul.is_none() {
                let k = std::fs::read_to_string(&l.src).ok().and_then(|src| {
                    crate::checker::sigpre::reg_dvd_asm(&src, Some(&l.func), xreg(reg).ok()? as u8)
                });
                if let Some(k) = k {
                    filled.trip_mul = Some(k);
                    res.insert("trip_multiple_from_sig".into(), json!(k));
                }
            }
        }
    }
    let a = &filled;
    if !a.near.is_empty() {
        if a.require_same_inputs {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert(
                "error".into(),
                json!("--property equivalence conflicts with --fp-near"),
            );
            return Ok(2);
        }
        res.insert("property".into(), json!("approximate-input-perturbation"));
    }
    // what the theorem assumes beyond the code (the specification; hints assume nothing)
    let mut assumptions: Vec<String> = a.ins.iter().map(|x| format!("input {x}")).collect();
    assumptions.extend(a.near.iter().map(|x| format!("input gap {x}")));
    if let Some(t) = &a.trip {
        if let Some((reg, n)) = t.rsplit_once(':') {
            assumptions.push(format!("trip count {reg} <= {n}"));
            if let Ok(k) = trip_mul(a) {
                if k > 1 {
                    assumptions.push(format!("trip count {reg} a multiple of {k}"));
                }
            }
        }
        assumptions.extend(a.arrays.iter().map(|x| format!("array {x}")));
        if let Some(o) = &a.aout {
            assumptions.push(format!("arrays read are {o} or disjoint from it"));
        }
    }
    assumptions.extend(a.stack_disjoint.iter().cloned());
    res.insert("assumptions".into(), json!(assumptions));
    let spec = match spec(a) {
        Ok(s) => s,
        Err(e) => {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(e));
            return Ok(2);
        }
    };
    let mut pre = a.stack_disjoint.clone();
    // the trip count at most N (as in the loop's `ALoop.Pre`, for a signed exit test: the vector
    // side's, a map loop's empty case) and a multiple of `--fp-trip-multiple` (the specification's,
    // never the lanes')
    let (ll, lr) = lanes(a).unwrap_or((1, 1));
    let mul = trip_mul(a).unwrap_or(1);
    {
        if let Some(t) = &a.trip {
            if let Some((reg, n)) = t.rsplit_once(':') {
                let r = xreg(reg).map_err(|e| format!("--fp-trip {e}"))?;
                let n: u64 = n.trim().parse().map_err(|_| format!("--fp-trip {t}"))?;
                pre.push(format!("(Tm.bnot (Tm.br .bltu (Tm.lit {n}) (Tm.var {r})))"));
                if mul > 1 {
                    pre.push(format!(
                        "(Tm.br .beq (Tm.rop .and (Tm.var {r}) (Tm.lit {})) (Tm.lit 0))",
                        mul - 1
                    ));
                }
            }
        }
    }
    let (kl, kr) = (lr.max(ll) / ll, lr.max(ll) / lr);
    let kl = kl * a.unroll.unwrap_or(1);
    let outs_l = outs
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let cert = format!(
        "{{ outs := [{outs_l}], zone := {zone}, pre := [{}] }}",
        pre.join(", ")
    );
    let original = format!(
        "def originalPre (s : Arm64.State) : Prop := ∀ f ∈ ([{}] : List Tm), f.B (Rel.Gen.entryEnv (M := ISA.AArch64.Rel.mach) s) = true\n\
         def originalObs : ISA.AArch64.Rel.Obs := ⟨[{outs_l}], {zone}⟩",
        pre.join(", ")
    );
    res.insert(
        "fp_spec".into(),
        json!({
            "left":l.func, "right":r.func, "eps":a.eps, "rel":a.rel, "fp32":a.fp32,
            "inputs":a.ins, "outputs":a.outs, "near":a.near, "arrays":a.arrays,
            "aout":a.aout, "trip":a.trip, "multiple":mul, "gpr":outs, "zone":zone,
            "lean_spec":spec, "lean_entry_and_observation":original
        }),
    );
    let goals = super::load_goals_a64(o, !o.kernel, tmp)?;
    if goals.iter().any(|g| !g.proof.proved()) {
        return Err("approximate proof requires all hand goals to be discharged".into());
    }
    let search_check = if goals.is_empty() {
        "ISA.AArch64.Rel.Approx.checkA"
    } else {
        "ISA.AArch64.Rel.Approx.checkWithA (decH hand (refutesT X.table X.search))"
    };
    let (chk, snd, table) = if !goals.is_empty() {
        (
            "ISA.AArch64.Rel.Approx.checkWithA (decH hand (refutesT cert.table cert.search))",
            "ISA.AArch64.Rel.Approx.checkWithA_sound (X := cert) (decH_sound hand_ok (refutesT_sound cert.table cert.search)) rel_ok",
            false,
        )
    } else if o.kernel {
        (
            "ISA.AArch64.Rel.Approx.checkAV",
            "ISA.AArch64.Rel.Approx.checkAV_sound (X := cert) rel_ok tab_ok",
            true,
        )
    } else {
        (
            "ISA.AArch64.Rel.Approx.checkA",
            "ISA.AArch64.Rel.Approx.checkA_sound (X := cert) rel_ok",
            false,
        )
    };
    let req = match loop_req(a) {
        Ok(r) => r,
        Err(e) => {
            res.insert("verdict".into(), json!("cert-error"));
            res.insert("error".into(), json!(e));
            return Ok(2);
        }
    };
    let header = format!(
        "import NoCompiler.ISA.AArch64.Rel.ApproxLoopInfer\nimport NoCompiler.ISA.AArch64.Rel.ApproxSig\nimport NoCompiler.ISA.AArch64.Rel.ApproxObs\n{}",
        super::header(l, r)
    );
    let header = if goals.is_empty() {
        header
    } else {
        super::goals_head(&header, &goals)?
    };
    // whether the signatures give the total theorem (stage 1 reports it)
    let typed_line = |ind: &str| {
        if typed {
            format!(
                "{ind}IO.println s!\"REL typed {{ISA.AArch64.Rel.Approx.typedOk sigL sigR X spec && ISA.AArch64.Rel.sigWeaker sigL sigR}}\"\n"
            )
        } else {
            String::new()
        }
    };
    // the refutations the approximate checker itself asks for (`withTableA`)
    let with_table = |x: &str, h: &str| {
        format!(
            "if {table} then ISA.AArch64.Rel.Approx.withTableA codeL DL eL codeR DR eR {x} spec {h} else {x}"
        )
    };
    // the least bound the check accepts, only on request (`--approx-bound`): computed once over
    // the paths (`boundA`); a map loop's elements are checked at the cut, so there a search of
    // many checks (`minEps`)
    let bound_line = |h: &str, ind: &str| {
        if !a.bound {
            String::new()
        } else if a.aout.is_none() {
            format!(
                "{ind}IO.println s!\"REL bound {{Rel.Approx.boundStr (ISA.AArch64.Rel.Approx.boundA codeL DL eL codeR DR eR X spec {h})}}\"\n"
            )
        } else {
            format!(
                "{ind}IO.println s!\"REL bound {{Rel.Approx.boundStr (Rel.Approx.minEps fun e =>\n{ind}  {search_check} codeL DL eL codeR DR eR X {{ spec with eps := e }} {h})}}\"\n"
            )
        }
    };
    let body = match &req {
        // the exact inference's cut at the loop head, then the loop's hints (ApproxLoopInfer.lean)
        Some(req) => format!(
            "def req : ISA.AArch64.Rel.Approx.LoopReq := {req}
-- one try: the certificate with the remainder loop's second entry or without; printed when it
-- is accepted or the last try
def run1 (two final : Bool) : IO Bool := do
  -- each phase's time (`REL time`, the report's `stage1_times`)
  let t0 ← IO.monoMsNow
  let X0 := ISA.AArch64.Rel.Approx.headCert codeL DL eL codeR DR eR
    {{ outs := [{outs_l}], zone := {zone}, pre := [{pre}] }} {kl} {kr} two (!{two})
  let t1 ← IO.monoMsNow
  IO.println s!\"REL time {{two}} cuts {{X0.cuts.length}} {{t1 - t0}}\"
  match ISA.AArch64.Rel.Approx.approxLoop codeL DL codeR DR X0 spec {{ req with twoEntry := two }} eL eR with
  | .ok (X1, H) =>
    let t2 ← IO.monoMsNow
    IO.println s!\"REL time {{two}} infer ok {{t2 - t1}}\"
    let X := {wt}
    let v := {search_check} codeL DL eL codeR DR eR X spec (some H)
    let t3 ← IO.monoMsNow
    IO.println s!\"REL time {{two}} check {{v}} {{t3 - t2}}\"
    if v || final then
      IO.println s!\"REL verdict {{v}}\"
{bound_h}{typed_h}      IO.println s!\"REL hint {{ISA.AArch64.Rel.Approx.AHint.toLean H}}\"
      IO.println s!\"REL cert {{X.toLean}}\"
    -- rejected: the first failing check (`explainA`: `REL stats`, `REL fail`)
    if !v && final then
      ISA.AArch64.Rel.Approx.explainA codeL DL eL codeR DR eR X spec (some H)
    pure v
  | .error e =>
    IO.println s!\"REL time {{two}} infer error {{(← IO.monoMsNow) - t1}}\"
    if final then
      IO.println \"REL verdict false\"
      IO.println s!\"REL why {{e}}\"
      IO.println s!\"REL cert {{X0.toLean}}\"
    pure false
#eval show IO Unit from do
  let ok ← if {two} then run1 false false else pure false
  if !ok then
    let _ ← run1 {two} true
  IO.println \"REL end\"
",
            pre = pre.join(", "),
            two = a.two_entry,
            wt = with_table("X1", "(some H)"),
            bound_h = bound_line("(some H)", "      "),
            typed_h = typed_line("      "),
        ),
        None => format!(
            "def cert0 : Cert := {cert}
#eval show IO Unit from do
  let X := {wt}
  IO.println s!\"REL verdict {{{search_check} codeL DL eL codeR DR eR X spec none}}\"
{bound_n}{typed_n}  IO.println s!\"REL cert {{X.toLean}}\"
  IO.println \"REL end\"
",
            wt = with_table("cert0", "none"),
            bound_n = bound_line("none", "  "),
            typed_n = typed_line("  "),
        ),
    };
    let stage1 =
        format!("{header}def spec : ISA.AArch64.Rel.Approx.ASpec := {spec}\n{body}end RelCheck\n");
    let Some((lr, ok)) = crate::equivalence::search_module(
        &tmp.join("Approx1.lean"),
        &stage1,
        "infer_seconds",
        res,
    )?
    else {
        return Ok(2);
    };
    // the least bound the check accepts (to within 2^-12, `minEps`): a report, not a proof
    if let Some(b) = crate::equivalence::rel_line(&lr.out, "bound") {
        if let Some((n, d)) = b.trim().split_once('/') {
            if let Some(v) = ratio_f64(n, d) {
                res.insert("bound".into(), json!(v));
            }
            res.insert("bound_exact".into(), json!(b.trim()));
        }
    }
    // stage 1's phases: `two-entry phase result ms` per try (`REL time`)
    let times: Vec<String> = lr
        .out
        .lines()
        .filter_map(|l| l.strip_prefix("REL time "))
        .map(|l| l.trim().to_string())
        .collect();
    if !times.is_empty() {
        res.insert("stage1_times".into(), json!(times));
    }
    if let Some(w) = crate::equivalence::rel_line(&lr.out, "why") {
        res.insert("why".into(), json!(w.trim()));
    }
    // a rejected certificate's first failing check (`explainA`), as the exact checker reports it
    if !ok {
        let mut why = Vec::new();
        crate::equivalence::observe::stage1(
            &lr.out,
            res,
            &mut why,
            nocompiler_typed::target::Target::Aarch64,
        );
        if let Some(w) = why.first() {
            res.entry("why").or_insert_with(|| json!(w));
        }
    }
    res.insert(
        "verdict".into(),
        json!(if ok { "accept" } else { "reject" }),
    );
    let total =
        typed && crate::equivalence::rel_line(&lr.out, "typed").is_some_and(|t| t.trim() == "true");
    if (trip_from_sig || o.require_typed) && !total {
        res.insert("verdict".into(), json!("reject"));
        res.insert(
            "why".into(),
            json!("a typed approximate proof requires signature entailment"),
        );
        return Ok(1);
    }
    if !ok || !o.proves() {
        return Ok(if ok { 0 } else { 1 });
    }
    let cert = crate::equivalence::rel_cert(&lr.out).ok_or("no certificate printed")?;
    let mut thms = if o.kernel {
        String::new()
    } else {
        "set_option nocompiler.native true\n".to_string()
    };
    if o.kernel {
        let (main, ents) = crate::equivalence::split_table(&cert)?;
        for (k, e) in ents.iter().enumerate() {
            thms += &format!("def ref_{k} : List (Tm × Bool) × List Logic.Cert := {e}\n");
        }
        thms += &format!(
            "\ndef cert : Cert := {main}\n\ntheorem tab_ok : TableOk cert.table := by nocompiler_table\n"
        );
    } else {
        thms += &format!("def cert : Cert := {cert}\n\n");
    }
    thms += &format!(
        "theorem rel_ok : {chk} codeL DL eL codeR DR eR cert spec hint = true := by nocompiler_kernel\n\
         /-- Any two finished runs from the same entry state whose declared inputs are finite floats\n    \
         within their bounds end alike, except that each declared output need only be a finite float\n    \
         within `spec.eps` of the other side's. -/\n\
         theorem approx_equiv : ISA.AArch64.Rel.Approx.ApproxEquiv codeL DL eL codeR DR eR\n    \
         originalPre originalObs spec := {snd}\n"
    );
    if typed {
        res.insert("typed_total".into(), json!(total));
    }
    // the total theorem assumes only the floating-point part (`ASpec.PreFP`): the trip count's
    // bound and multiple and the arrays' separation are entailed by the left signature
    if total {
        if let Some(Value::Array(xs)) = res.get_mut("assumptions") {
            for x in xs.iter_mut() {
                if let Some(t) = x.as_str() {
                    if t.starts_with("trip count ") || t.starts_with("arrays read are ") {
                        *x = json!(format!("{t} (entailed by the left signature)"));
                    }
                }
            }
        }
    }
    if total {
        let claim = super::typed_total("ISA.AArch64.Rel.Approx.ObsEq originalObs spec.toF s", "a");
        let finish = super::typed_finish("a", "(ISA.AArch64.Rel.sigWeaker_sound weaker_ok hpL eR)");
        let (prefix, start) = if a.witness.is_some() {
            ("Satisfiable ∧ ", "refine ⟨pre_satisfiable, ?_⟩")
        } else {
            ("", "")
        };
        thms += &format!("
theorem chkL : fnL.check codeL = true := by nocompiler_check
theorem chkR : fnR.check codeR = true := by nocompiler_check
theorem typed_ok : ISA.AArch64.Rel.Approx.typedOk sigL sigR cert spec = true := by nocompiler_kernel
theorem weaker_ok : ISA.AArch64.Rel.sigWeaker sigL sigR = true := by nocompiler_kernel
/-- Both functions finish, meet their signatures, and agree on what the caller observes up to the
    tolerances, from the original signature's inputs with the floating-point values in range. -/
theorem total_approx : {prefix}∀ (T : Typed.TokEnv) (s : Arm64.State) (a : Logic.Val × Typed.TokFp)
    (heL : ISA.AArch64.Entry DL eL s) (hpL : (ISA.AArch64.Typed.Sig.spec sigL T).pre a s)
    (hmL : ISA.AArch64.Mapped ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s) s.mem)
    (heR : ISA.AArch64.Entry DR eR (s.setPC eR))
    (hmR : ISA.AArch64.Mapped ((ISA.AArch64.Typed.Sig.spec sigR T).perm a (s.setPC eR)) (s.setPC eR).mem)
    (hkL : ISA.AArch64.Protected codeL ((ISA.AArch64.Typed.Sig.spec sigL T).perm a s))
    (hkR : ISA.AArch64.Protected codeR ((ISA.AArch64.Typed.Sig.spec sigR T).perm a (s.setPC eR)))
    (hfp : spec.PreFP s),
    (∃ sL sR, ISA.AArch64.Rel.Run codeL DL s sL ∧ ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR) ∧
    (∀ sL, ISA.AArch64.Rel.Run codeL DL s sL → (ISA.AArch64.Typed.Sig.spec sigL T).Done a s sL) ∧
    (∀ sR, ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR → (ISA.AArch64.Typed.Sig.spec sigR T).Done a (s.setPC eR) sR) ∧
    (∀ sL sR, ISA.AArch64.Rel.Run codeL DL s sL → ISA.AArch64.Rel.Run codeR DR (s.setPC eR) sR →
      ISA.AArch64.Rel.Approx.ObsEq originalObs spec.toF s sL sR) ∧
    {claim} := by
  {start}
  intro T s a heL hpL hmL heR hmR hkL hkR hfp
  have h := ISA.AArch64.Rel.Approx.approx_of_sig (X := cert) (ISA.AArch64.Typed.Fn.check_sound fnL codeL T chkL)
    (ISA.AArch64.Typed.Fn.check_sound fnR codeR T chkR) approx_equiv typed_ok s a a heL hpL hmL heR
    (ISA.AArch64.Rel.sigWeaker_sound weaker_ok hpL eR) hmR hkL hkR hfp
  {finish}
");
    }
    // the hints (not part of the statement: `approx_equiv` mentions `spec` only)
    let hint = match crate::equivalence::rel_line(&lr.out, "hint") {
        Some(t) if req.is_some() => format!("some {}", t.trim()),
        _ => "none".to_string(),
    };
    let linked =
        o.typed_images.is_none() && crate::deployment::image::is_elf_pair(&o.left, &o.right);
    let witnessed = a.witness.is_some();
    if let Some(witness) = &a.witness {
        let entry = if total {
            let (_, ns, id) = l.export.as_ref().ok_or("missing typed signature")?;
            include_str!("fp_typed_witness.lean.in").replace(
                "ORIGINAL_SIG",
                &format!("{}.sig_{id}", super::side_ns(l, ns)),
            )
        } else {
            include_str!("fp_witness.lean.in").to_owned()
        }
        .replace("WITNESS_STATE", &witness.lean(a)?)
        .replace("LOGICAL_VALUES", &format!("{:?}", witness.valuation));
        thms = format!("{entry}\n{thms}");
        if !linked && !total {
            thms += "\ntheorem fixed_approx : Satisfiable ∧ ISA.AArch64.Rel.Approx.ApproxEquiv codeL DL eL codeR DR eR originalPre originalObs spec := ⟨pre_satisfiable, approx_equiv⟩\n";
        }
    }
    let (imports, theorem) = if linked {
        if total {
            return Err("ELF binding for typed total approximation is unavailable".into());
        }
        let (claim, derivation, name, relation) = if o.require_refinement {
            thms += "\ntheorem candidate_returns : ISA.AArch64.Rel.ExactVec.Leaf codeR DR eR false := by verify_leaf\n";
            (
                "Satisfiable ∧ ",
                "⟨pre_satisfiable, ISA.AArch64.Rel.Approx.refine_of_return approx_equiv candidate_returns⟩",
                "bound_fp_refinement",
                "Refinement",
            )
        } else if witnessed {
            (
                "Satisfiable ∧ ",
                "⟨pre_satisfiable, approx_equiv⟩",
                "bound_approx",
                "ApproxEquiv",
            )
        } else {
            ("", "approx_equiv", "bound_approx", "ApproxEquiv")
        };
        thms += &super::bound_statement(
            l,
            r,
            if o.kernel {
                "decide +kernel"
            } else {
                "native_decide"
            },
            name,
            &format!(
                "{claim}ISA.AArch64.Rel.Approx.{relation} codeL DL eL codeR DR eR originalPre originalObs spec"
            ),
            derivation,
        )?;
        (
            "import NoCompiler.Deployment.Replacement.InPlace.L2\n",
            if o.require_refinement {
                "RelCheck.bound_fp_refinement"
            } else {
                "RelCheck.bound_approx"
            },
        )
    } else {
        (
            "",
            if witnessed && !total {
                "RelCheck.fixed_approx"
            } else {
                approx_theorem(total)
            },
        )
    };
    let (imports, theorem) = if o.typed_images.is_some() && total {
        crate::equivalence::bind_typed(o, &mut thms, theorem);
        (
            crate::equivalence::BIND_IMPORTS,
            crate::equivalence::BOUND_TYPED,
        )
    } else {
        (imports, theorem)
    };
    let module = format!(
        "import NoCompiler.ISA.AArch64.Rel.ApproxWitness\n{imports}{header}{original}\ndef spec : ISA.AArch64.Rel.Approx.ASpec := {spec}\n\
         def hint : Option ISA.AArch64.Rel.Approx.AHint := {hint}\n{thms}\nend RelCheck\n"
    );

    res.insert("theorem".into(), json!(theorem));
    let p = crate::equivalence::prove_module(
        &module,
        theorem,
        crate::equivalence::path_policy(o.kernel, !goals.is_empty()),
        o.kernel,
        tmp,
        res,
    )?;
    if p.good {
        let artifact = std::fs::read(tmp.join("Stage2.lean")).map_err(|e| e.to_string())?;
        res.insert(
            "proof_sha256".into(),
            json!(format!("{:x}", Sha256::digest(artifact))),
        );
        res.insert(
            "typed_pre_satisfiability_verified".into(),
            json!(witnessed && total),
        );
        res.insert("pre_satisfiability_verified".into(), json!(witnessed));
        res.insert(
            "positive_trip_verified".into(),
            json!(witnessed && a.trip.is_some()),
        );
        res.insert("termination_verified".into(), json!(total));
        res.insert(
            "original_run_implies_candidate_run".into(),
            json!(total || o.require_refinement),
        );
        res.insert(
            "candidate_return_verified".into(),
            json!(o.require_refinement),
        );
        res.insert("fixed_contract_verified".into(), json!(fixed && witnessed));
    }
    if p.good && linked {
        super::check_elf_hashes(l, r)?;
        res.insert(
            "elf_binding".into(),
            json!({"left":l.elf_sha256,"right":r.elf_sha256}),
        );
    }
    res.insert(
        "proof".into(),
        json!(match (p.good, total) {
            (true, _) if o.require_refinement => "approx-refinement",
            (true, true) if !a.near.is_empty() => "approx-perturbation-total",
            (true, false) if !a.near.is_empty() => "approx-perturbation-partial",
            (true, true) => "approx-total",
            (true, false) => "approx-partial",
            _ => "failed",
        }),
    );
    Ok(if p.good {
        0
    } else {
        crate::equivalence::record_proof_failure(res, &p.run, p.audit.as_deref())
    })
}

#[cfg(test)]
mod tests {
    use super::rat;

    #[test]
    fn stack_disjoint_contract_checks_sizes_and_registers() {
        let parse = |text| {
            serde_json::from_str::<super::StackDisjoint>(text)
                .unwrap()
                .predicates()
        };
        assert_eq!(
            parse(r#"{"stack_bytes":16,"buffers":[{"register":"x0","bytes":128}]}"#)
                .unwrap()
                .len(),
            3
        );
        for invalid in [
            r#"{"stack_bytes":0,"buffers":[{"register":"x0","bytes":128}]}"#,
            r#"{"stack_bytes":16,"buffers":[{"register":"sp","bytes":128}]}"#,
            r#"{"stack_bytes":16,"buffers":[{"register":"x0","bytes":0}]}"#,
            r#"{"stack_bytes":16,"buffers":[{"register":"x0","bytes":18446744073709551615}]}"#,
        ] {
            assert!(parse(invalid).is_err());
        }
    }

    #[test]
    fn fixed_claim_cannot_be_relaxed() {
        use super::{ApproxArgs, contract, spec};
        let src = "#~ fp f --fp32 --outs none --fp-aout x2 --fp-trip x1:32 --approx 1e-6";
        for mut a in [
            ApproxArgs {
                eps: "1".into(),
                ..Default::default()
            },
            ApproxArgs {
                rel: Some("0.1".into()),
                ..Default::default()
            },
            ApproxArgs {
                outs: vec!["x4".into()],
                ..Default::default()
            },
        ] {
            assert!(contract(&mut a, src, "f").is_err());
        }
        let mut a = ApproxArgs {
            eps: "0.0000010".into(),
            ..Default::default()
        };
        contract(&mut a, src, "f").unwrap();
        assert_eq!(a.eps, "1e-6");
        assert!(contract(&mut a, "#~ fp f --fp-out d0", "f").is_err());
        for (fp32, width) in [(true, 4), (false, 8)] {
            let mut a = ApproxArgs {
                fp32,
                eps: "0".into(),
                outs: vec!["x3".into()],
                ..Default::default()
            };
            for off in 1..=width {
                a.ins = vec!["[x0]:1..1".into(), format!("[{off}+x0]:0..0")];
                assert_eq!(spec(&a).is_ok(), off == width);
            }
            a.ins = vec!["[x0-1]:1..1".into(), "[x0]:0..0".into()];
            assert!(spec(&a).is_err());
        }
    }

    #[test]
    fn fixed_input_contract() {
        use super::{ApproxArgs, contract};
        for invalid in [
            "#~ fp f",
            "#~ fp f --fp-out d0@0",
            "#~ fp f --outs none --fp-out d0@0 --fp-trip 16",
            "#~ fp f --fp-out x3@0 --fp-trip x2:16 --fp-elem 1",
        ] {
            assert!(contract(&mut ApproxArgs::default(), invalid, "f").is_err());
        }
        let source = "#~ fp f --outs none --fp-in d0:1 --fp-in [x1+8]:2 --fp-out d0@0.000001";
        let args = |v: &str| ApproxArgs {
            ins: vec![v.into()],
            ..Default::default()
        };
        for v in ["v0.0:0..0", "d1:1", "[8+x1]:1"] {
            assert!(contract(&mut args(v), source, "f").is_err());
        }
        for v in ["v0.0:1", "[8+x1]:2"] {
            let mut a = args(v);
            contract(&mut a, source, "f").unwrap();
            assert_eq!(a.ins, ["d0:1", "[x1+8]:2"]);
        }
        for mut a in [
            ApproxArgs {
                near: vec!["d0:d1:0".into()],
                ..Default::default()
            },
            ApproxArgs {
                trip_mul: Some(4),
                ..Default::default()
            },
            ApproxArgs {
                arrays: vec!["x0:1".into()],
                ..Default::default()
            },
        ] {
            assert!(contract(&mut a, source, "f").is_err());
        }
    }

    #[test]
    fn representable_intersections_and_gap_chains() {
        use super::{ApproxArgs, spec};
        let mut a = ApproxArgs {
            eps: "0".into(),
            outs: vec!["s0".into()],
            fp32: true,
            ..Default::default()
        };
        for v in ["2^-150..2^-150", "16777217..16777217", "2^128..2^129"] {
            a.ins = vec![format!("s0:{v}")];
            assert!(spec(&a).is_err());
        }
        a.ins = vec!["s0:2^-149..2^-149".into()];
        spec(&a).unwrap();
        a.ins = vec!["[x1+8]:0..0.1".into(), "[8+x1]:0.1..1".into()];
        assert!(spec(&a).is_err());
        a.ins = vec!["s0:1..1".into(), "s2:0..0".into()];
        a.near = vec!["s1:s2:0.4".into(), "s1:s0:0.6".into()];
        assert!(spec(&a).is_err()); // 0.4 is not representable.
        a.near = vec!["s1:s2:0.5".into(), "s1:s0:0.5".into()];
        spec(&a).unwrap();
    }

    #[test]
    fn output_contract_matches_canonical_operands() {
        use super::{ApproxArgs, contract, spec};

        for (output, declaration) in [("d0", "v0.0"), ("x0 + 0x8", "8 + x0"), ("s0", "v0.0")] {
            let fp32 = output == "s0";
            let declaration = declaration.replace(' ', "");
            let src = format!(
                "#~ fp f --outs none --fp-out {declaration}@0.000001{}",
                if fp32 { " --fp32" } else { "" }
            );
            let settings = |bound| ApproxArgs {
                eps: "0".into(),
                outs: vec![format!("{output}@{bound}")],
                ..Default::default()
            };
            assert!(
                contract(&mut settings("1"), &src, "f")
                    .unwrap_err()
                    .contains("conflicts")
            );
            let mut matching = settings("0.000001");
            contract(&mut matching, &src, "f").unwrap();
            assert_eq!(matching.outs.len(), 1);
            assert!(spec(&matching).is_ok());
        }

        let mut args = ApproxArgs {
            eps: "0".into(),
            outs: vec!["d0@1".into(), "v0.0@1".into()],
            ..Default::default()
        };
        assert!(
            contract(&mut args, "", "f")
                .unwrap_err()
                .contains("duplicate")
        );
        assert!(spec(&args).unwrap_err().contains("duplicate"));
        args.outs.clear();
        assert!(
            contract(&mut args, "#~ fp f --fp-out d0@1 --fp-out v0.0@1", "f")
                .unwrap_err()
                .contains("duplicate")
        );
    }

    #[test]
    fn total_claim_is_audited_independently_of_partial_theorem() {
        use super::approx_theorem;
        use nocompiler_proof::{axioms::run_lean, lean_dir::default_lean_dir};

        assert_eq!(approx_theorem(false), "RelCheck.approx_equiv");
        assert_eq!(approx_theorem(true), "RelCheck.total_approx");
        if std::env::var_os("NOCOMPILER_LEAN_TESTS").as_deref() != Some("1".as_ref()) {
            return;
        }
        let good = "import Lean\nnamespace RelCheck\ntheorem approx_equiv : True := trivial\ntheorem total_approx : True := approx_equiv\nend RelCheck";
        let bad = good.replace(
            "theorem total_approx : True := approx_equiv",
            "axiom untrusted : True\ntheorem total_approx : True := untrusted",
        );
        let dir = default_lean_dir();
        assert!(run_lean(&dir, good, approx_theorem(true)).is_ok());
        assert!(run_lean(&dir, &bad, approx_theorem(false)).is_ok());
        assert!(
            run_lean(&dir, &bad, approx_theorem(true))
                .unwrap_err()
                .contains("untrusted")
        );
    }

    #[test]
    fn rationals() {
        assert_eq!(rat("1e-9").unwrap(), "((1 : Rat) / 10 ^ 9)");
        assert_eq!(rat("0.25").unwrap(), "((25 : Rat) / 10 ^ 2)");
        assert_eq!(rat("1024").unwrap(), "((1024 : Rat) * 10 ^ 0)");
        assert_eq!(rat("3/4").unwrap(), "((3 : Rat) / 4)");
        assert_eq!(rat("2^-30").unwrap(), "((2 : Rat) ^ (-30 : Int))");
        assert!(rat("-1").is_err());
        assert!(rat("x").is_err());
    }

    #[test]
    fn big_ratio() {
        let n = format!("5{}", "0".repeat(300));
        let d = format!("1{}", "0".repeat(316));
        let v = super::ratio_f64(&n, &d).unwrap();
        assert!((v - 5e-16).abs() < 1e-30);
        assert_eq!(super::ratio_f64("3", "4"), Some(0.75));
    }

    #[test]
    fn ranges() {
        use super::range;
        assert_eq!(
            range("2").unwrap(),
            "⟨-((2 : Rat) * 10 ^ 0), ((2 : Rat) * 10 ^ 0)⟩"
        );
        assert_eq!(
            range("-1..0.5").unwrap(),
            "⟨(-((1 : Rat) * 10 ^ 0)), ((5 : Rat) / 10 ^ 1)⟩"
        );
        assert!(range("1..0").is_err());
        assert!(range("1.00000000000000000001..1").is_err());
        assert!(range("2^-1100..0").is_err());
        assert!(range("-1e-1000..-2e-1000").is_err());
        assert!(range("1/3..0.33333333333333333333").is_err());
        assert!(range("2^-1100..2^-1099").is_err());
        for iv in ["0.1..0.1", "-0.1..-0.1", "2^1024..2^1025"] {
            assert!(range(iv).is_err());
        }
        for iv in [
            "2^-1074..2^-1074",
            "-2^-1074..-2^-1074",
            "-2^-1100..0",
            "1..1",
        ] {
            assert!(range(iv).is_ok());
        }
        assert!(range("x..1").is_err());
        let args = super::ApproxArgs {
            eps: "1".into(),
            outs: vec!["d0".into()],
            ins: vec!["d0:1..2".into(), "v0.0:-2..-1".into()],
            ..Default::default()
        };
        assert!(
            super::spec(&args)
                .unwrap_err()
                .contains("contradictory ranges")
        );
    }
}
