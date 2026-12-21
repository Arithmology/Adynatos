"""Audit every finite list of sparse coordinate families against simultaneous local tests."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify


def submit(ks,out):
    saved = HERE/'verified'
    libs = {m:saved/(m+'.lean') for m in ['Links','LocalForms','CubesTrial']}
    libs.update(ModularRoots=saved/'Claims.lean',FamilyCover=ROOT/'lean/FamilyCover.lean',
                Coverage=HERE/'Coverage.lean')
    ns = 'ThreeCubes'
    claims,goals = {},{}
    for k in ks:
        claims[str(k)] = (f'{ns}.outside{k}',f'{ns}.Escapes {k}',
                          f'exact {ns}.escape ({ns}.ofPasses simultaneous_{k})')
        goals[str(k)] = dict(status='UNKNOWN',reason='Congruences leave triples outside the union.')
    claims['282'] = (f'{ns}.outside282',f'{ns}.Escapes 282 ∧ ∃ x y z : ℤ, x^3+y^3+z^3=282',
                     f'have eq : (-5:ℤ)^3+4^3+7^3=282 := by decide\n'
                     f'  exact ⟨{ns}.escape ({ns}.ofSolution eq),-5,4,7,eq⟩')
    return certify(dict(targets=ks,control=282),out,libs,claims,goals)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    audit = submit(json.loads((ROOT/'targets.json').read_text()),parser.parse_args().out)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
