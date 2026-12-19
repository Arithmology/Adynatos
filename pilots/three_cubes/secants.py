"""Test the general secant rule with a proved height floor for signed cubes."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify, require
from secant import search


def submit(ks, out):
    require(ks and all(type(k) is int and 0<k<1000 for k in ks)
            and len(ks)==len(set(ks)), 'expected distinct positive targets below 1000')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in
            ['Reduction','Sieve','Rules','Descent','Spread','Secant','AffineCubic']}
    libs.update({m:ROOT/(m+'.lean') for m in ['Cone','Product']})
    libs['SecantTrial'] = HERE/'SecantTrial.lean'
    inputs, claims, goals = {}, {}, {}
    for k in ks:
        key = str(k)
        point = search([1,1,1],k,205)
        inputs[key] = dict(weights=[1,1,1],target=k,floor=205,anchor=point)
        goals[key] = dict(status='UNKNOWN',reason='no certified secant')
        if point:
            args = ' '.join(map(str,point))
            claims[key] = (f'SignedCubes.secant_{k}', f'SignedCubes.Trial {k} {args}',
                           'exact SignedCubes.trial (by decide +kernel) '
                           '(by decide +kernel) (by decide +kernel)')
            goals[key].update(theorem=claims[key][0],reason='contracted point is nonintegral')
        print(k,point,flush=True)
    claims['affine'] = ('SignedCubes.affine_limit','Adynatos.AffineCubic.Rigidity',
                        'exact Adynatos.AffineCubic.rigid')
    audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for key,row in goals.items():
        print(key,row['status'],row['reason'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
