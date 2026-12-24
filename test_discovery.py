"""Run live proof search and both checkers when the local toolchain is installed."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, search, tool_env
from benchmark import baseline

ENV = tool_env()
TOOLS = ('lean', 'leanexport', 'nanoda_bin')


@unittest.skipUnless(all(shutil.which(x, path=ENV['PATH']) for x in TOOLS),
                     'requires Lean, leanexport and Nanoda')
class DiscoveryTests(unittest.TestCase):
    def test_baseline(self):
        cases = {'negative': '∀ x : ℤ, x = 1 → False', 'positive': '∀ x : ℤ, x < x → False'}
        self.assertEqual(baseline(cases, 'grind'), {'positive'})
        with self.assertRaisesRegex(RuntimeError, 'Unknown identifier'):
            baseline({'malformed': 'NotAPropositionName'}, 'grind')

    def test_intermediate_arguments(self):
        # Three-cube controls: 4 and 5 fail modulo 9, while 3, 6 and 42 have solutions.
        cases = {f'test_{k}': f'∀ x y z : ℤ, x^3+y^3+z^3 = {k} → False' for k in (4, 5, 3, 6, 42)}
        cases.update(json.loads((ROOT/'examples/lemmas/inputs.json').read_text()))
        # A three-step chain whose first step must survive premise ranking.
        cases['preimage'] = json.loads((ROOT/'theorem_cases.json').read_text())['preimage']
        cases.update({
            'power_n': '∀ (a b m : ℤ) (n : ℕ), a ≡ b [ZMOD m] → ¬ m ∣ b^n-a^n → False',
            'image': "∀ (α β : Type) (s : Set α) (t : Set β) (f : α → β), "
                     "s.Nonempty → f '' s ⊆ t → ¬ t.Nonempty → False",
            'abs_zero': '∀ x : ℤ, |2*x+1| = 0 → False',
            'squares': '∀ x y : ℤ, x^2 + 2 = y^2 → False',
            'opaque': '∀ (f : ℤ → ℤ) (x : ℤ), (f x)^2 = -1 → False',
            'linear': '∀ x y : ℤ, 4*x - 2*y = -1 → False',
            'alias': '∀ a b : ℕ, a = b → a.Prime → ¬ b.sqrt < b → False',
            'compound': '∀ (f g : ℕ → ℕ) (a b : ℕ), f a = g b → (f a).Prime → ¬ (g b).sqrt < g b → False',
            'shared': '∀ x : ℤ, x^2+x = 1 → False',
            'both_sides': '∀ x : ℤ, x^2 = x+1 → False',
            'two_terms': '∀ x y : ℤ, x^2+x + (y^2+y) = 1 → False',
            'opaque_repeat': '∀ (f : ℤ → ℤ) (x : ℤ), (f x)^2+f x = 1 → False',
            'transported': '∀ x y : ℤ, x = y → x^2+y = 1 → False',
            'distinct': '∀ x y : ℤ, x^2+y = 1 → False',
            'different_args': '∀ (f : ℤ → ℤ) (x y : ℤ), (f x)^2+f y = 1 → False',
            'shared_ok': '∀ x : ℤ, x^2+x = 2 → False',
            # Counterexamples include a=b=2, m=5 and x=0, y=1 respectively.
            'mismatch': '∀ a b m : ℤ, a ≡ b [ZMOD m] → ¬ m ∣ b^3-a^2 → False',
            'linear_ok': '∀ x y : ℤ, 4*x - 2*y = -2 → False',
            'empty': "∀ (s t : Set ℕ) (f : ℕ → ℕ), s.Nonempty → t ⊆ f '' s → ¬ t.Nonempty → False",
        })
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            report = search(cases, 3, out)
            self.assertEqual((report['lean'], report['nanoda']), ('PASS','PASS'))
            self.assertEqual(report['proof_format'], 'lean_terms')
            rows = report['results']
            self.assertEqual({k for k,r in rows.items() if r['status']=='UNKNOWN'},
                             {'test_3','test_6','test_42','mismatch','linear_ok','empty',
                              'distinct','different_args','shared_ok'})
            for k in ('alias','compound','transported'):
                self.assertIn('Eq.mp', rows[k]['used'])
            for k in ('shared','both_sides','two_terms','opaque_repeat','transported'):
                self.assertIn('rejectShared mod 2 ', rows[k]['used'][-1])
            for k in ('power_n','power_mod','image','abs_zero'):
                self.assertEqual(rows[k]['depth'], 2)
            for k,m in [('test_4',9),('test_5',9),('squares',4),('linear',2),('abs_zero',2)]:
                self.assertIn(f'reject mod {m} ', rows[k]['used'][-1])
            # No search code or precompiled project modules in the replay directory.
            subprocess.run(['lean','--stdin'],input=(out/'Claims.lean').read_bytes(),
                           cwd=tmp,env=ENV,check=True,stdout=subprocess.PIPE)

    def assert_rejected(self, example):
        source = (ROOT/'lean/AdynatosResidues.lean').read_text() + '\nopen Adynatos.Residues\n' + example
        # A local lean/ directory can shadow Lean/ on case-insensitive filesystems.
        with tempfile.TemporaryDirectory() as tmp:
            proc = subprocess.run(['lean','--stdin'], input=source, cwd=tmp, env=ENV,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('Application type mismatch', proc.stdout)

    def test_bad_certificate(self):
        # Squares can equal one. Falsely claiming disjoint images must fail in Lean.
        self.assert_rejected("""
example (x : ℤ) (h : x^2 = 1) : False :=
  reject 3 ((Form.atom x).pow 2) (Form.lit 1) (Nat.succ_pos 2) (Eq.refl true) h
""")

    def test_bad_shared_certificate(self):
        # A certificate for the same term cannot identify two unrelated values.
        self.assert_rejected("""
example (x y : ℤ) (h : x^2+y = 1) : False :=
  rejectShared 2 (((Form.var 0).pow 2).add (.var 0)) (.lit 1) [x]
    (Nat.succ_pos 1) (Eq.refl true) h
""")


if __name__ == '__main__':
    unittest.main()
