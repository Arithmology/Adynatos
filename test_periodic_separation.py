"""A limitation certificate must not become an exclusion of its parent."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics import periodic
from leanpipe import certify,tool_env
from recheck import recheck


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
class PeriodicSeparation(unittest.TestCase):
    def test_limit(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = periodic.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(set(audit['results']),{'criterion','branch','overlap','limit'})
            self.assertEqual(json.loads((out/'obligations.json').read_text()),
                             dict(method_limit=['primeC'],cubic_refutations=[]))
            recheck(out,quiet=True)

    def test_both_directions(self):
        claims = {
            'residues':('Check.residues',"""
    Adynatos.Periodic.Separated (fun x => x%2=0) (fun x => x%2=1)""","""by_contra no
  obtain ⟨x,y,_,_,hx,hy,eq⟩ := (Adynatos.Periodic.criterion _ _).mpr no 2 (by decide) 0
  change x%2=y%2 at eq
  omega"""),
            'powers':('Check.powers',"""
    ¬Adynatos.Periodic.Separated (fun x => ∃ a : ℤ, x = a^2)
      (fun y => ∃ b : ℤ, y = 2*b^2)""","""apply (Adynatos.Periodic.criterion _ _).mp
  intro m hm H
  let t := (m:ℤ)*(|H|+1)
  have mm : 1 ≤ (m:ℤ) := by omega
  have large : |H|+1 ≤ t := le_mul_of_one_le_left (by positivity) mm
  have high : H < t^2 := by
    have := le_abs_self H
    have := abs_nonneg H
    nlinarith
  refine ⟨t^2,2*t^2,high,by nlinarith,⟨t,rfl⟩,⟨t,rfl⟩,?_⟩
  exact Int.modEq_iff_dvd.mpr ⟨t*(|H|+1),by unfold t;ring⟩""")
        }
        with tempfile.TemporaryDirectory() as tmp:
            libs = {k:v for k,v in periodic.libraries().items() if k in ('PeriodicSeparation','Links')}
            audit = certify({},Path(tmp)/'proofs',libs,claims,{})
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
