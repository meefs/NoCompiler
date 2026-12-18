#!/usr/bin/env python3
"""Evaluate one fixed tolerance against the same AArch64 ELF run by QEMU."""
import argparse
import hashlib
import json
import math
import os
from decimal import Decimal, InvalidOperation
from pathlib import Path
import subprocess
import time

N = 1000
KIND = {
    'dot_prod': 'reduce2', 'power': 'stat1', 'mean': 'stat1', 'rms': 'stat1',
    'scale': 'map1s', 'offset': 'map1s', 'add': 'map2', 'mult': 'map2',
    'negate': 'map1', 'abs': 'map1',
}
DOMAINS = {
    'reduce2': dict(outputs=['x3'], trip=f'x2:{N}', arrays=['x0:1', 'x1:1']),
    'stat1': dict(outputs=['x2'], trip=f'x1:{N}', arrays=['x0:1']),
    'map2': dict(array_output='x2', trip=f'x3:{N}', arrays=['x0:1', 'x1:1']),
    'map1s': dict(array_output='x1', trip=f'x2:{N}', arrays=['x0:1'], inputs=['s0:1']),
    'map1': dict(array_output='x1', trip=f'x2:{N}', arrays=['x0:1']),
}
VARIANTS = ['ref', 'fma', 'unroll', 'o3', 'o3fast', 'neon', 'vec2', 'vec2fast', 'vec4fast']
CANDS = VARIANTS
if os.environ.get('CANDS'):
    CANDS = os.environ['CANDS'].split(',')
HARNESS = r'''
#include <stdio.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef float f32;
static uint64_t s = 88172645463325252ull;
static f32 rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (f32)((double)(s >> 11) / 9007199254740992.0 * 2.0 - 1.0); }
%(decl)s
int main(void) {
  static f32 a[%(N)d + 8], b[%(N)d + 8], o1[%(N)d + 8], o2[%(N)d + 8];
  double maxd = 0, maxr = 0;
  unsigned zeros = 0, zero_mismatches = 0, signed_zero_changes = 0;
  for (int t = 0; t < 2000; t++) {
    uint32_t n = t < 1000 ? %(N)d : (uint32_t)((s >> 20) %% (%(N)d + 1));
    for (int i = 0; i < %(N)d + 8; i++) { a[i] = rnd(); b[i] = rnd(); }
    f32 k = rnd();
    memset(o1, 0, sizeof o1); memset(o2, 0, sizeof o2);
    %(call)s
    for (uint32_t i = 0; i < %(m)s; i++) {
      if (!isfinite(o1[i]) || !isfinite(o2[i])) {
        fprintf(stderr, "non-finite output trial=%%d index=%%u ref=%%a cand=%%a\\n",
                t, i, (double)o1[i], (double)o2[i]);
        return 1;
      }
      double d = fabs((double)o1[i] - (double)o2[i]);
      if (d > maxd) maxd = d;
      if (o1[i] == 0) {
        zeros++;
        if (o2[i] != 0) zero_mismatches++;
        else if (signbit(o1[i]) != signbit(o2[i])) signed_zero_changes++;
      } else {
        double r = d / fabs((double)o1[i]);
        if (r > maxr) maxr = r;
      }
    }
  }
  printf("%%.17g %%.17g %%u %%u %%u\n", maxd, maxr, zeros, zero_mismatches, signed_zero_changes);
  return 0;
}
'''
CALL = {
    'reduce2': ('void ref(const f32*,const f32*,uint32_t,f32*); void cand(const f32*,const f32*,uint32_t,f32*);',
                'ref(a,b,n,o1); cand(a,b,n,o2);', '1'),
    'stat1': ('void ref(const f32*,uint32_t,f32*); void cand(const f32*,uint32_t,f32*);',
              'if (n == 0) n = 1; ref(a,n,o1); cand(a,n,o2);', '1'),
    'map2': ('void ref(const f32*,const f32*,f32*,uint32_t); void cand(const f32*,const f32*,f32*,uint32_t);',
             'ref(a,b,o1,n); cand(a,b,o2,n);', 'n'),
    'map1s': ('void ref(const f32*,f32,f32*,uint32_t); void cand(const f32*,f32,f32*,uint32_t);',
              'ref(a,k,o1,n); cand(a,k,o2,n);', 'n'),
    'map1': ('void ref(const f32*,f32*,uint32_t); void cand(const f32*,f32*,uint32_t);',
             'ref(a,o1,n); cand(a,o2,n);', 'n'),
}

def build(args, f, v):
    d = Path(f'{args.out}.d') / f'{f}.{v}'
    d.mkdir(parents=True, exist_ok=True)
    decl, call, m = CALL[KIND[f]]
    (d / 'h.c').write_text(HARNESS % dict(decl=decl, call=call, m=m, N=N))
    for side, var in (('ref', 'ref'), ('cand', v)):
        subprocess.run(['llvm-objcopy', f'--redefine-sym=arm_{f}_f32={side}',
                        args.sdir / f'{f}.{var}.o', d / f'{side}.o'], check=True, capture_output=True)
    cc = [os.environ.get('CC_AARCH64', 'clang'), '--target=aarch64-linux-gnu',
          f'--sysroot={args.sysroot}', '-fuse-ld=lld', '-static', '-O1', '-fno-fast-math']
    elf = d / 'test.elf'
    subprocess.run([*cc, d / 'h.c', d / 'ref.o', d / 'cand.o', '-lm', '-o', elf],
                   check=True, capture_output=True)
    return elf


def code_hashes(elf, names=('ref', 'cand')):
    """Compare the bytes at the two final function symbols in .text."""
    sections = subprocess.check_output(['llvm-readelf', '-SW', elf], text=True)
    text, = [line.split(']', 1)[1].split() for line in sections.splitlines()
             if '] .text ' in line]
    address, offset, size = (int(n, 16) for n in text[2:5])
    data = elf.read_bytes()[offset:offset + size]
    symbols = subprocess.check_output(['llvm-nm', '-S', '--defined-only', elf], text=True)
    result = {}
    for name in names:
        entry, = [line.split() for line in symbols.splitlines() if line.endswith(' ' + name)]
        start = int(entry[0], 16) - address
        length = int(entry[1], 16)
        if length == 0 or start < 0 or start + length > len(data):
            raise ValueError(f'{name} outside .text')
        result[name] = hashlib.sha256(data[start:start + length]).hexdigest()
    return result


def difftest(elf):
    p = subprocess.run(['qemu-aarch64-static', elf], capture_output=True, text=True,
                       check=True, timeout=120)
    a, r, zeros, mismatch, signs = p.stdout.split()
    if not all(math.isfinite(float(x)) for x in (a, r)):
        raise ValueError('non-finite error metric')
    return dict(observed_abs=float(a), observed_rel=None if int(mismatch) else float(r),
                zero_references=int(zeros), zero_mismatches=int(mismatch),
                signed_zero_changes=int(signs))


def diagnostic(exc):
    msg = getattr(exc, 'stderr', None) or str(exc)
    return (msg.decode(errors='replace') if isinstance(msg, bytes) else msg)[-500:]


def contract_bytes(digest, f, eps):
    spec = dict(precision='f32', absolute=eps, exact_outputs=[], **DOMAINS[KIND[f]])
    return json.dumps(dict(original_sha256=digest, function='ref', spec=spec),
                      sort_keys=True, separators=(',', ':')).encode()


def command_for(binary, elf, v, lanes, explore):
    command = [binary, 'prove', f'{elf}:ref', f'{elf}:cand', '--target', 'aarch64',
               '--contract', str(elf.with_suffix('.contract')), '--keep', str(elf.parent / 'proof')]
    if v == 'unroll':
        command += ['--fp-unroll', '4']
    if lanes:
        command += ['--fp-lanes', lanes]
    if explore:
        command.append('--approx-bound')
    return command


def prove(args, elf, v, lanes):
    command = command_for(args.bin, elf, v, lanes, args.explore_bound)
    start = time.monotonic()
    try:
        p = subprocess.run(command, capture_output=True, text=True, timeout=args.timeout + 30,
                           env=dict(os.environ, REL_TIMEOUT=str(args.timeout)))
        try:
            report = json.loads(p.stdout.strip().splitlines()[-1])
            if not isinstance(report, dict):
                raise ValueError('invalid JSON report')
        except (ValueError, IndexError):
            report = {'error': p.stderr[-500:] or 'invalid or missing proof report'}
        code = p.returncode
    except subprocess.TimeoutExpired:
        report, code = {'error': 'proof timed out'}, 124
    return dict(command=command, lanes=lanes, seconds=time.monotonic() - start,
                exit_code=code, report=report)


def accepted(attempt, digest):
    report = attempt['report']
    return (attempt['exit_code'] == 0 and report.get('verdict') == 'accept'
            and report.get('status') == 'proved'
            and digest is not None and report.get('theorem') == 'RelCheck.bound_approx'
            and report.get('elf_binding') == {'left': digest, 'right': digest}
            and report.get('proof') == 'approx-partial'
            and report.get('contract_source') == 'elf-contract'
            and report.get('pre_satisfiability_verified') is True
            and report.get('positive_trip_verified') is True
            and report.get('fixed_contract_verified') is True
            and isinstance(report.get('assumptions'), list))


def evaluate(args, f, v):
    started = time.monotonic()
    row = dict(func=f, cand=v, eps=args.eps, trip_max=N, trip_multiple=1, attempts=[], verdict='error',
               mode='exploration' if args.explore_bound else 'fixed')
    try:
        reference = args.sdir / f'{f}.ref.o'
        row['reference_sha256'] = hashlib.sha256(reference.read_bytes()).hexdigest()
        elf = build(args, f, v)
        digest = hashlib.sha256(elf.read_bytes()).hexdigest()
        contract = contract_bytes(digest, f, args.eps)
        elf.with_suffix('.contract').write_bytes(contract)
        row.update(contract_sha256=hashlib.sha256(contract).hexdigest(),
                   performance='unmeasured', deployment_verified=False, optimization_verified=False)
        hashes = code_hashes(elf)
        row.update(elf=str(elf), sha256=digest, code_sha256=hashes,
                   identical_code=hashes['ref'] == hashes['cand'])
        try:
            row.update(difftest(elf))
            row['test'] = ('pass' if Decimal.from_float(row['observed_abs']) <= Decimal(args.eps)
                           else 'exceeds tolerance')
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            row.update(test='error', observed_error=diagnostic(exc))
        first = '1:2' if v.startswith('vec2') else None if v in ('ref', 'fma') else '1:4'
        for lanes in dict.fromkeys([first, None, '1:2', '1:4', '1:8']):
            attempt = prove(args, elf, v, lanes)
            row['attempts'].append(attempt)
            j = attempt['report']
            row.update(lanes=lanes, assumptions=j.get('assumptions'), proof=j.get('proof'),
                       bound=j.get('bound'), exit_code=attempt['exit_code'])
            if accepted(attempt, digest):
                row.update(verdict='accept', final_attempt_seconds=attempt['seconds'],
                           proof_sha256=j.get('proof_sha256'), axioms=j.get('axioms'))
                row.pop('why', None)
                break
            row['verdict'] = 'reject' if j.get('verdict') == 'reject' else 'error'
            if j.get('verdict') == 'accept':
                row['why'] = 'invalid proof report or ELF binding'
                break
            row['why'] = str(j.get('why') or j.get('error') or j.get('verdict') or 'no verdict')[:500]
            if attempt['exit_code'] not in (0, 1) or 'timed out' in row['why']:
                break
        if hashlib.sha256(elf.read_bytes()).hexdigest() != digest:
            raise ValueError('ELF changed during verification')
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        row.update(verdict='error', error=diagnostic(exc))
    row['seconds'] = time.monotonic() - started
    row['failed_seconds'] = sum(a['seconds'] for a in row['attempts'] if not accepted(a, row.get('sha256')))
    row['proof_attempt_seconds'] = sum(a['seconds'] for a in row['attempts'])
    row['bound_search_seconds'] = row['proof_attempt_seconds'] if args.explore_bound else 0
    for key in ('infer_seconds', 'kernel_seconds'):
        values = [a['report'].get(key) for a in row['attempts']]
        row[key] = sum(values) if values and all(isinstance(x, (int, float)) for x in values) else None
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bin', help='path to nocompiler-rel')
    parser.add_argument('sdir', type=Path)
    parser.add_argument('sysroot', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('functions', nargs='*')
    parser.add_argument('--eps', required=True, help='fixed absolute tolerance for every attempt')
    parser.add_argument('--explore-bound', action='store_true', help='diagnostic run excluded from fixed results')
    parser.add_argument('--timeout', type=int, default=120)
    args = parser.parse_args()
    try:
        eps = Decimal(args.eps)
        if not eps.is_finite() or eps < 0 or args.timeout <= 0:
            parser.error('expected finite nonnegative eps and positive timeout')
    except InvalidOperation:
        parser.error('invalid tolerance')
    if set(args.functions) - KIND.keys() or not CANDS or len(set(CANDS)) != len(CANDS) or any(
            v not in VARIANTS for v in CANDS):
        parser.error('unknown function, duplicate or invalid candidate')
    if Path(f'{args.out}.d').exists():
        parser.error('artifact directory already exists, choose a fresh output path')
    with args.out.open('x') as out:
        for f in KIND:
            if args.functions and f not in args.functions:
                continue
            for v in CANDS:
                row = evaluate(args, f, v)
                line = json.dumps(row, allow_nan=False)
                print(line, file=out, flush=True)
                print(line, flush=True)


if __name__ == '__main__':
    main()
