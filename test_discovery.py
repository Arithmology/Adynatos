"""Run live proof search and both checkers when the local toolchain is installed."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, search, tool_env

ENV = tool_env()
TOOLS = ('lean', 'leanexport', 'nanoda_bin')


@unittest.skipUnless(all(shutil.which(x, path=ENV['PATH']) for x in TOOLS),
                     'requires Lean, leanexport and Nanoda')
class DiscoveryTests(unittest.TestCase):
    def test_intermediate_arguments(self):
        pilot = ROOT / 'pilots/three_cubes'
        cases = json.loads((pilot/'controls/inputs.json').read_text())
        cases.update(json.loads((pilot/'links/inputs.json').read_text()))
        cases.update({
            'power_n': '∀ (a b m : ℤ) (n : ℕ), a ≡ b [ZMOD m] → ¬ m ∣ b^n-a^n → False',
            'image': "∀ (α β : Type) (s : Set α) (t : Set β) (f : α → β), "
                     "s.Nonempty → f '' s ⊆ t → ¬ t.Nonempty → False",
            'abs_zero': '∀ x : ℤ, |2*x+1| = 0 → False',
            'squares': '∀ x y : ℤ, x^2 + 2 = y^2 → False',
            'opaque': '∀ (f : ℤ → ℤ) (x : ℤ), (f x)^2 = -1 → False',
            'linear': '∀ x y : ℤ, 4*x - 2*y = -1 → False',
            # Counterexamples include a=b=2, m=5 and x=0, y=1 respectively.
            'mismatch': '∀ a b m : ℤ, a ≡ b [ZMOD m] → ¬ m ∣ b^3-a^2 → False',
            'linear_ok': '∀ x y : ℤ, 4*x - 2*y = -2 → False',
            'empty': "∀ (s t : Set ℕ) (f : ℕ → ℕ), s.Nonempty → t ⊆ f '' s → ¬ t.Nonempty → False",
        })
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            report = search(cases, 2, out)
            self.assertEqual((report['lean'], report['nanoda']), ('PASS','PASS'))
            self.assertEqual(report['proof_format'], 'lean_terms')
            rows = report['results']
            self.assertEqual({k for k,r in rows.items() if r['status']=='UNKNOWN'},
                             {'test_3','test_6','test_42','mismatch','linear_ok','empty'})
            for k in ('power_n','power_mod','image','abs_zero'):
                self.assertEqual(rows[k]['depth'], 2)
            for k,m in [('test_4',9),('test_5',9),('squares',4),('linear',2),('abs_zero',2)]:
                self.assertIn(f'reject mod {m} ', rows[k]['used'][-1])
            # No search code or precompiled project modules in the replay directory.
            subprocess.run(['lean','--stdin'],input=(out/'Claims.lean').read_bytes(),
                           cwd=tmp,env=ENV,check=True,stdout=subprocess.PIPE)

    def test_bad_certificate(self):
        # Squares can equal one. Falsely claiming disjoint images must fail in Lean.
        source = (ROOT/'Residues.lean').read_text() + """
open Adynatos.Residues
example (x : ℤ) (h : x^2 = 1) : False :=
  reject 3 ((Form.atom x).pow 2) (Form.lit 1) (Nat.succ_pos 2) (Eq.refl true) h
"""
        # A local lean/ directory can shadow Lean/ on case-insensitive filesystems.
        with tempfile.TemporaryDirectory() as tmp:
            proc = subprocess.run(['lean','--stdin'], input=source, cwd=tmp, env=ENV,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('Application type mismatch', proc.stdout)


if __name__ == '__main__':
    unittest.main()
