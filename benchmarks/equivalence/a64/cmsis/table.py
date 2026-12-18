#!/usr/bin/env python3
"""Summarize CMSIS JSONL. Keep proof, differential test and baseline counts separate."""
import argparse
from types import SimpleNamespace
import collections
import tempfile
import json
import hashlib
import math
import subprocess
from decimal import Decimal, InvalidOperation
from pathlib import Path
from run import N, KIND, DOMAINS, accepted, contract_bytes, command_for, code_hashes, prove, build, difftest, VARIANTS


def matches_record(row):
    """Require the exact command, fixed contract and retained proof inputs."""
    try:
        f, v, eps = row['func'], row['cand'], row['eps']
        if not isinstance(eps, str) or not Decimal(eps).is_finite() or Decimal(eps) < 0:
            return False
        if row['trip_max'] != N or row['trip_multiple'] != 1:
            return False
        attempt = row['attempts'][-1]
        elf, digest = Path(row['elf']), row['sha256']
        j = attempt['report']
        cmd = attempt['command']
        if (not accepted(attempt, digest) or row['exit_code'] != 0
                or cmd != command_for(cmd[0], elf, v, attempt['lanes'], False)
                or row['lanes'] != attempt['lanes'] or row['proof'] != j['proof']
                or row['assumptions'] != j['assumptions']):
            return False
        domain = DOMAINS[KIND[f]]
        expected = dict(left='ref', right='cand', eps=eps, rel=None, fp32=True,
                        inputs=domain.get('inputs', []), outputs=domain.get('outputs', []), near=[],
                        arrays=domain['arrays'], aout=domain.get('array_output'),
                        trip=domain['trip'], multiple=1, gpr=[], zone=0)
        spec = j['fp_spec']
        if any(spec[key] != value for key, value in expected.items()):
            return False
        contract = contract_bytes(digest, f, eps)
        if (not digest or hashlib.sha256(elf.read_bytes()).hexdigest() != digest
                or elf.with_suffix('.contract').read_bytes() != contract
                or not hashlib.sha256(contract).hexdigest() == row['contract_sha256'] == j['contract_sha256']):
            return False
        hashes = code_hashes(elf)
        if hashes != row['code_sha256'] or row['identical_code'] is not (hashes['ref'] == hashes['cand']):
            return False
        proof = (elf.parent / 'proof' / 'Stage2.lean').read_bytes()
        if not hashlib.sha256(proof).hexdigest() == row['proof_sha256'] == j['proof_sha256']:
            return False
        source = proof.decode().splitlines()
        if (f"def spec : ISA.AArch64.Rel.Approx.ASpec := {spec['lean_spec']}" not in source
                or not all(line in source for line in spec['lean_entry_and_observation'].splitlines())
                or 'theorem pre_satisfiable : Satisfiable := by' not in source
                or not any('Satisfiable ∧ ISA.AArch64.Rel.Approx.ApproxEquiv' in line for line in source)
                or not any(line.startswith('theorem bound_approx ') for line in source)):
            return False
        axioms = j['axioms']
        allowed = {'propext', 'Classical.choice', 'Quot.sound'}
        allowed.update(f'RelCheck.{name}._native.native_decide.ax_1_1'
                       for name in ('parsedL', 'parsedR', 'boundL', 'boundR', 'rel_ok'))
        return (isinstance(axioms, list) and bool(axioms) and row['axioms'] == axioms
                and set(axioms) <= allowed)
    except (KeyError, IndexError, TypeError, ValueError, InvalidOperation, AttributeError,
            OSError, subprocess.SubprocessError):
        return False


def replay(row, policy):
    """Recompute the proof using trusted settings. Never run a command from JSON."""
    f, v = row['func'], row['cand']
    if f not in KIND or v not in VARIANTS or row['eps'] != policy.eps:
        return False
    try:
        reference = policy.reference_dir / f'{f}.ref.o'
        if hashlib.sha256(reference.read_bytes()).hexdigest() != row['reference_sha256']:
            return False
        with tempfile.TemporaryDirectory() as tmp:
            # Link only from an evaluator-controlled object set and sysroot.
            # The recorded executable and any shell command in the record are untrusted.
            args = SimpleNamespace(out=Path(tmp) / 'fresh', sdir=policy.reference_dir,
                                   sysroot=policy.sysroot)
            elf = build(args, f, v)
            digest = hashlib.sha256(elf.read_bytes()).hexdigest()
            if digest != row['sha256'] or code_hashes(elf) != row['code_sha256']:
                return False
            elf.with_suffix('.contract').write_bytes(contract_bytes(digest, f, policy.eps))
            observed = difftest(elf)
            absolute = observed['observed_abs']
            if (not 0 <= absolute < math.inf or Decimal.from_float(absolute) > Decimal(policy.eps)
                    or any(row[k] != value for k, value in observed.items())):
                return False
            lanes = row['lanes']
            if lanes not in (None, '1:2', '1:4', '1:8'):
                return False
            attempt = prove(policy, elf, v, lanes)
            fresh, prior = attempt['report'], row['attempts'][-1]['report']
            return (accepted(attempt, digest) and all(fresh[key] == prior[key] for key in
                    ('fp_spec', 'contract_sha256', 'assumptions', 'theorem', 'axioms')))
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError):
        return False


def classification(row, policy=None):
    if row.get('verdict') != 'accept':
        return 'rejected' if row.get('verdict') == 'reject' else 'error or missing'
    if row.get('mode') == 'exploration':
        return 'bound exploration'
    if row.get('mode') != 'fixed' or not matches_record(row):
        return 'unverified record'
    if row['cand'] == 'ref':
        return 'reference check'
    if row.get('identical_code') is not False:
        return 'identical or unverified code'
    absolute = row.get('observed_abs')
    if (row.get('test') != 'pass' or row.get('observed_error')
            or type(absolute) not in (int, float) or not 0 <= absolute < math.inf
            or Decimal.from_float(absolute) > Decimal(row['eps'])):
        return 'proof accepted, test failed or missing'
    if policy is None:
        return 'consistent record, no independent replay'
    if not replay(row, policy):
        return 'reference, tolerance or proof replay failed'
    return 'variant passed proof and test'


def cell(value):
    if value is None:
        return '—'
    if isinstance(value, float):
        return f'{value:.5g}'
    return str(value).replace('|', r'\|').replace('\n', ' ')


def table(rows, policy=None):
    counts = collections.defaultdict(collections.Counter)
    seen = set()
    print('| function | variant | input domain | tolerance | verdict | run class | test | abs | rel | zero mismatches | sign changes | all s | failed s | inference s | Lean proof s | bound run s | final proof attempt s | assumptions | diagnostic |')
    print('|' + '---|' * 19)
    for row in rows:
        key = (row['func'], row['cand'])
        if key in seen:
            raise ValueError(f'duplicate pair {key}')
        seen.add(key)
        label = classification(row, policy)
        n, k = row.get('trip_max'), row.get('trip_multiple')
        domain = f'n ≤ {n}, n % {k} = 0' if n and k else 'unspecified domain'
        counts[(domain, row.get('eps'))][label] += 1
        errors = [str(row[k]) for k in ('why', 'error', 'observed_error') if row.get(k)]
        fields = [*key, domain, row.get('eps'), row.get('verdict'), label, row.get('test'),
                  row.get('observed_abs'), row.get('observed_rel'), row.get('zero_mismatches'),
                  row.get('signed_zero_changes'), row.get('seconds'), row.get('failed_seconds'),
                  row.get('infer_seconds'), row.get('kernel_seconds'), row.get('bound_search_seconds'),
                  row.get('final_attempt_seconds'), row.get('assumptions'), ' / '.join(errors)]
        print('| ' + ' | '.join(map(cell, fields)) + ' |')
    print()
    for (domain, eps), group in counts.items():
        print(f'### {domain}, ε = {cell(eps)}')
        for name, count in group.most_common():
            print(f'- {name}: {count}')
        print()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('records', type=Path)
    parser.add_argument('--replay-with', dest='bin', help='trusted nocompiler-rel binary')
    parser.add_argument('--reference-dir', type=Path, help='trusted reference object directory')
    parser.add_argument('--sysroot', type=Path, help='trusted sysroot for the independent link')
    parser.add_argument('--eps', help='preselected tolerance for independent replay')
    parser.add_argument('--timeout', type=int, default=120)
    parser.set_defaults(explore_bound=False)
    args = parser.parse_args()
    supplied = [args.bin, args.reference_dir, args.sysroot, args.eps]
    if any(supplied) and not all(supplied):
        parser.error('replay needs --replay-with, --reference-dir, --sysroot and --eps together')
    with args.records.open() as source:
        table((json.loads(line) for line in source), args if args.bin else None)
