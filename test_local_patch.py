"""A repair can pass all constant evaluations without preserving a varying one."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics import patch
from leanpipe import certify, tool_env
from recheck import recheck


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class LocalPatch(unittest.TestCase):
    def test_limit_only(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)/'evidence'
            result = patch.run(folder)
            self.assertEqual(result['roots'],[r for r,_,_ in patch.claims().values()])
            info = json.loads((folder/'obligations.json').read_text())
            self.assertEqual(info['cubic_refutations'],[])
            self.assertEqual(info['method_limit'],['primeC'])
            recheck(folder,quiet=True)

    def test_constancy_matters(self):
        # The changed place is true, the base family is constantly false,
        # and integrality forces exactly the identity function.
        prop = """∃ Q : Bool → Bool,
    Adynatos.LocalPatch.Repair (fun _ => false) (fun i x => x = i)
      (fun i => i = true) Q ∧ Q true ≠ false"""
        proof = """refine ⟨id,⟨fun _ => rfl,?_⟩,by decide⟩
  intro i h
  cases i
  · rfl
  · exact False.elim (h rfl)"""
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)/'evidence'
            certify({},folder,{'LocalPatch':patch.ROOT/'lean'/'LocalPatch.lean'},
                    {'varies':('Check.varies',prop,proof)},{})
            recheck(folder,quiet=True)


if __name__=='__main__':
    unittest.main()
