"""Boundary and missing-representative checks for unbounded ideal coverage."""
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics.coverage import FIELDS, ROOT, cutoff
from research.known_cubics.characters import norm, six, two
from class_coverage import IDEALS, NS, claim
from leanpipe import certify, tool_env
from recheck import recheck


class ClassCoverage(unittest.TestCase):
    def test_strict_bound(self):
        # The rational majorant is exactly 100. A table through 99 is insufficient.
        self.assertEqual(cutoff(2,1,157**2-1),99)
        self.assertEqual(cutoff(2,1,157**2),100)
        self.assertEqual(cutoff(2,1,157**2+1),100)
        self.assertEqual(cutoff(1,0,1),1)
        self.assertEqual(cutoff(4,2,144),1)
        for data in [(0,0,1),(3,2,108),(3,-1,108),(3,1,0),(3,1,108.0),(True,0,1)]:
            with self.assertRaises(ValueError):
                cutoff(*data)

    def test_applications(self):
        self.assertEqual({tag:cutoff(*data) for tag,data in FIELDS.items()},
                         {'cube2':2,'cube10':4,'cube6':8,'pair2_10':599,'pair2_6':388})

    def test_equal_prime_powers_are_insufficient(self):
        # The cubic of 6 splits modulo 7 and the cubic of 2 has no root.
        self.assertEqual([[i for i in range(7) if i**3%7==d] for d in (6,2)],[[3,5,6],[]])
        x,y = (13,-3,-2),(7,0,0)
        self.assertEqual((norm(6,*x),norm(2,*y)),(7**3,7**3))
        self.assertNotEqual((six(*x)+two(*y))%3,0)

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_certificates(self):
        missing = f"""∀ (K : Type) [Field K] [NumberField K] (A : Type) [AddMonoid A]
    (D : Submonoid {IDEALS}) (χ : {IDEALS} → A) (B : ℕ) (P : {IDEALS}),
    (P : Ideal (NumberField.RingOfIntegers K)).IsPrime →
    Ideal.absNorm (P : Ideal (NumberField.RingOfIntegers K)) ≤ B →
    (∀ J ∈ D, χ J = 0 →
      ClassGroup.mk0 J ≠ ClassGroup.mk0 P ∧ ClassGroup.mk0 J ≠ (ClassGroup.mk0 P)⁻¹) →
    ¬ {NS}Covers D χ B"""
        proof = """intro K _ _ A _ D χ B P prime le absent covers
  obtain ⟨J, mem, zero, eq⟩ := covers P prime le
  exact eq.elim (absent J mem zero).1 (absent J mem zero).2"""
        cases = {'boundary':claim(2,1,157**2), 'degreeFour':claim(4,2,144),
                 'missing':('missingRepresentative',missing,proof)}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = certify({},out,{'ClassCoverage':ROOT/'lean/ClassCoverage.lean'},cases,{})
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            recheck(out,quiet=True)
