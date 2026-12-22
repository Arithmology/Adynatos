"""Check both signs of the modular relaxation of the discovered bands."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify


def submit(targets,out):
    local = ROOT/'pilots/three_cubes/verified'
    libs = {m:local/(m+'.lean') for m in ['Links','LocalForms','CubesTrial']}
    libs.update(LocalSeven=local/'Claims.lean',BandLimit=ROOT/'lean/BandLimit.lean',
                SignedBands=HERE/'SignedBands.lean')
    claims = {f'limit{k}':(f'Checked.limit{k}',f'Trials.Signed {k} ∧ Trials.Signed (-{k})',
                            f'exact Trials.signs (by decide) simultaneous_{k}') for k in targets}
    return certify(dict(targets=targets),out,libs,claims,{})


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    audit = submit(json.loads((ROOT/'targets.json').read_text()),args.out)
    print(audit['lean'],audit['nanoda'],audit['roots'])
