"""Certify a family-wide integrality obstruction and test its scope."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from integrality import exclusion
from leanpipe import certify
from pencil import search
from rays import expr


def claim(k,cert,witness=None):
    ns = 'SignedCubes.ScaleTrial'
    d,*nums = cert['rows']
    x = nums.pop(cert['index']-1)
    args = ' '.join(f'({a})' for a in d[::-1])
    functions = ' '.join(f'(fun t => {expr(f)})' for f in (x,*nums))
    prop = f'{ns}.Trial {k} (Adynatos.ScaleWitness.cubic {args}) {functions}'
    lines = [f'apply {ns}.certify',
             f'· apply Adynatos.ScaleWitness.large {args} {cert["C"]} _',
             '    (by decide) (by decide) (by decide)',
             '  intro t',f'  refine ⟨{expr(cert["U"])}, {expr(cert["V"])}, ?_⟩',
             '  unfold Adynatos.ScaleWitness.cubic', '  ring',
             '· intro t','  unfold Adynatos.ScaleWitness.cubic','  ring',
             '· intro t','  unfold Adynatos.ScaleWitness.cubic']
    lines.extend('  '+s for s in exclusion(d,x,cert['gap']).splitlines())
    if witness:
        a,b,c = witness
        prop += f' ∧ (∃ x y z : ℤ, x^3+y^3+z^3={k})'
        lines.insert(0,f'refine ⟨?_,{a},{b},{c},by decide⟩')
    return f'{ns}.family_{k}',prop,'\n  '.join(lines)


def submit(ks,out):
    inputs,claims,goals = {},{},{}
    points = json.loads((HERE/'points.json').read_text())
    # The same conclusion holds on surfaces with known integer points.
    controls = {3:(-5,4,4),6:(-1,-1,2)}
    for k in [*ks,*controls]:
        witness = controls.get(k)
        pair = [[1,*witness]]*2 if witness else [p[:4] for p in points[str(k)]]
        cert = search([-k,1,1,1],*pair)
        if not cert:
            raise ValueError(f'no certified family candidate for {k}')
        inputs[str(k)] = cert
        claims[str(k)] = claim(k,cert,witness)
        if not witness:
            goals[str(k)] = dict(status='UNKNOWN',remaining='no coverage of all integer points')
    libs = {m:HERE/'verified'/(m+'.lean') for m in ['Links','LocalForms']}
    libs.update(Integrality=ROOT/'lean/Integrality.lean',ScaleWitness=HERE/'ScaleWitness.lean',
                ScaleTrial=HERE/'ScaleTrial.lean')
    return certify(inputs,out,libs,claims,goals)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    targets = json.loads((ROOT/'targets.json').read_text())
    audit = submit(targets,args.out)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for k in targets:
        print(k,'family excluded for every integer parameter, original UNKNOWN')
