"""Run with python3 -B test_reporting.py. The harness tests use the host C compiler."""
import copy
import contextlib
import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import run
import table


class Reporting(unittest.TestCase):
    def test_reject_without_reason(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            table.table([dict(func='dot_prod', cand='example', verdict='reject', why='')])
        self.assertIn('rejected: 1', out.getvalue())
        self.assertNotIn('proved', out.getvalue())

    def test_domains(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            table.table(dict(func="add", cand=v, verdict="reject", eps="1e-6",
                             trip_max=run.N, trip_multiple=1)
                        for v in ("ref", "neon", "unroll"))
        self.assertNotIn("n % 4", out.getvalue())
        self.assertIn("n % 1 = 0, ε = 1e-6\n- rejected: 3", out.getvalue())

    def test_duplicate(self):
        row = dict(func='add', cand='fma', verdict='reject')
        with contextlib.redirect_stdout(io.StringIO()), self.assertRaises(ValueError):
            table.table([row, row])

    def test_fixed_tolerance_and_controls(self):
        args = SimpleNamespace(eps='1e-6', explore_bound=False, timeout=5, bin='rel')
        digest = run.hashlib.sha256(b'fixture').hexdigest()
        contract = run.contract_bytes(digest, 'add', args.eps)
        artifact = 'def spec : ISA.AArch64.Rel.Approx.ASpec := example\nentry\ntheorem pre_satisfiable : Satisfiable := by\ntheorem bound_approx (m : Nat)\nSatisfiable ∧ ISA.AArch64.Rel.Approx.ApproxEquiv\n'.encode()
        spec = dict(left='ref', right='cand', eps=args.eps, rel=None, fp32=True,
                    inputs=[], outputs=[], arrays=['x0:1','x1:1'], near=[], trip='x3:1000',
                    aout='x2', multiple=1, gpr=[], zone=0, lean_spec='example',
                    lean_entry_and_observation='entry')
        report = dict(positive_trip_verified=True, pre_satisfiability_verified=True, theorem='RelCheck.bound_approx', elf_binding=dict(left=digest, right=digest),
                      verdict='accept', status='proved', proof='approx-partial', fp_spec=spec,
                      contract_source='elf-contract', fixed_contract_verified=True, axioms=['propext'],
                      proof_sha256=run.hashlib.sha256(artifact).hexdigest(),
                      contract_sha256=run.hashlib.sha256(contract).hexdigest(),
                      assumptions=['array x0:1'], infer_seconds=2, kernel_seconds=1)
        hashes = {'ref': 'a', 'cand': 'b'}
        with tempfile.TemporaryDirectory() as tmp, patch.object(table, 'code_hashes', return_value=hashes):
            args.sdir = args.sysroot = Path(tmp)
            (args.sdir / 'add.ref.o').write_bytes(b'reference')
            elf = Path(tmp) / 'test.elf'
            elf.write_bytes(b'fixture')
            proof = elf.parent / 'proof' / 'Stage2.lean'
            proof.parent.mkdir()
            proof.write_bytes(artifact)
            with patch.object(run, 'build', return_value=elf), \
                    patch.object(run, 'code_hashes', return_value=hashes), \
                    patch.object(run, 'difftest', return_value={'observed_abs': 0}), \
                    patch.object(run.subprocess, 'run', side_effect=[
                        subprocess.CompletedProcess([], 1, '{"verdict":"reject"}', ''),
                        subprocess.CompletedProcess([], 0, run.json.dumps(report), '')]):
                row = run.evaluate(args, 'add', 'fma')
            self.assertEqual(len(row['attempts']), 2)
            for attempt in row['attempts']:
                cmd = attempt['command']
                self.assertEqual(Path(cmd[cmd.index('--contract') + 1]).read_bytes(), contract)
                self.assertNotIn('--approx-bound', cmd)
                self.assertEqual(cmd[2:4], [f'{elf}:ref', f'{elf}:cand'])
            self.assertEqual(row['failed_seconds'], row['attempts'][0]['seconds'])
            passed = 'variant passed proof and test'
            self.assertEqual(table.classification(row), 'consistent record, no independent replay')
            args.reference_dir = Path(tmp)
            with patch.object(table, 'build', return_value=elf), \
                    patch.object(table, 'difftest', return_value={'observed_abs': 0}) as test, \
                    patch.object(table, 'prove', return_value=row['attempts'][-1]) as verify:
                self.assertEqual(table.classification(row, args), passed)
                self.assertEqual(verify.call_count, 1)
                test.return_value = {'observed_abs': 1.0}
                self.assertNotEqual(table.classification(row, args), passed)
                test.return_value = {'observed_abs': 0}
                args.eps = '1'
                self.assertNotEqual(table.classification(row, args), passed)
                args.eps = '1e-6'
                verify.return_value = row['attempts'][0]
                self.assertNotEqual(table.classification(row, args), passed)
                verify.return_value = row['attempts'][-1]
                (args.sdir / 'add.ref.o').write_bytes(b'changed data')
                self.assertFalse(table.replay(row, args))
            missing = copy.deepcopy(row)
            del missing['attempts'][-1]['report']['pre_satisfiability_verified']
            self.assertEqual(table.classification(missing), 'unverified record')
            for fields in (dict(cand='ref'), dict(identical_code=True), dict(mode='exploration'),
                           dict(test='error'), dict(observed_error='crash'), dict(test='exceeds tolerance'),
                           dict(eps='0'), dict(trip_max=4), dict(trip_multiple=4), dict(observed_abs=1),
                           dict(observed_abs=float('nan')), dict(observed_abs=-1), dict(assumptions=[]),
                           dict(sha256='bad'), dict(proof_sha256='bad'), dict(axioms=['sorryAx'])):
                self.assertNotEqual(table.classification(dict(row, **fields), args), passed, fields)
            for fields in (dict(eps='1'), dict(trip='x3:4'), dict(aout='x4'), dict(left='cand')):
                changed = copy.deepcopy(row)
                changed['attempts'][-1]['report']['fp_spec'].update(fields)
                self.assertEqual(table.classification(changed), 'unverified record')
            for fields in (dict(exit_code=1), dict(command=['rel','prove','--approx','1','--fp-trip','x3:4'])):
                changed = copy.deepcopy(row)
                changed['attempts'][-1].update(fields)
                self.assertEqual(table.classification(changed), 'unverified record')
            proof.write_bytes(b'changed')
            self.assertEqual(table.classification(row), 'unverified record')
        self.assertEqual(table.classification(row), 'unverified record')

    def test_metrics(self):
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / 'h'
            for left, right in [('0.5', 'NAN'), ('NAN', '0'), ('0', 'INFINITY'),
                                ('-INFINITY', '0'), ('0', '-0.0'), ('0', '0.1'), ('1e-30', '0')]:
                code = run.HARNESS % dict(decl='', call=f'o1[0]={left}; o2[0]={right};',
                                          m='1', domain='', N=1)
                subprocess.run(['cc', '-x', 'c', '-', '-o', exe, '-lm'], input=code, text=True, check=True)
                p = subprocess.run([exe], capture_output=True, text=True)
                if 'NAN' in (left, right) or 'INFINITY' in left + right:
                    self.assertNotEqual(p.returncode, 0)
                    self.assertIn('non-finite', p.stderr)
                else:
                    self.assertEqual(p.returncode, 0)
                    absolute, relative, zeros, mismatch, signs = map(float, p.stdout.split())
                    if right == '-0.0':
                        self.assertEqual((absolute, signs), (0, 2000))
                    elif left == '0':
                        self.assertEqual((zeros, mismatch), (2000, 2000))
                    else:
                        self.assertEqual(relative, 1)


if __name__ == '__main__':
    unittest.main()
