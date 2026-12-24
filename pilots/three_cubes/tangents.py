"""Check tangent restrictions and concrete exact descents on diagonal cubics."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify, require
import tangent


def submit(ks, out):
    libs = {'AdynatosCatalogue':ROOT/'lean/AdynatosCatalogue.lean', 'Jump':ROOT/'lean/Jump.lean',
            'Tangent':ROOT/'lean/Tangent.lean'}
    inputs, claims, goals = {}, {}, {}
    weights = (1,1,1)
    for k in ks:
        key = str(k)
        cert = tangent.obstruction(weights,k)
        require(cert, f'no simultaneous witness for {k}')
        inputs[key] = dict(weights=weights,target=k,**cert)
        claims[key] = tangent.claim(f'SignedCubes.tangent_{k}',weights,k,cert)
        goals[key] = dict(status='UNKNOWN',theorem=claims[key][0],
                          reason='necessary conditions on moves do not exclude solutions')
        print(k,goals[key]['status'],cert['modulus'],cert['point'],flush=True)
    claims['count'] = ('SignedCubes.normal_count',
        '(Adynatos.Tangent.axes 2).length=49 ∧ '
        '((Adynatos.Tangent.axes 2).filter (fun h => decide (3 ∣ Adynatos.Tangent.sum h))).length=16',
        'decide +kernel')
    for i,(a,x) in enumerate([(weights,(34,7,-23)),(weights,(6,-3,1)),((1,2,-3),(2,5,4))]):
        step = tangent.descend(a,x)
        require(step, f'no integral descent for {a} at {x}')
        k = tangent.form(a,x)
        key = f'step_{i}'
        inputs[key] = dict(weights=a,target=k,**step)
        args = ' '.join(map(tangent.vector,[x,step['normal'],step['image']]))
        claims[key] = (f'SignedCubes.{key}',
                       f'Adynatos.Tangent.ExampleStep {tangent.vector(a)} ({k}) {args}',
                       'decide +kernel')
        print(a,k,x,'→',step['image'],flush=True)
    audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
