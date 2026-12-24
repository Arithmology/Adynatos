"""Test one simultaneous projection on all signed solutions and on non-solutions."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from jump import expr
from leanpipe import certify
import projection


def survivor(k,limit=120):
    for bound in (12,50,limit):
        if bound>limit:
            continue
        for x,y,z in combinations(range(-bound,bound+1),3):
            r = x**3+y**3+z**3-k
            if r and r%9==0 and all(abs(s)>1 and r%s==0 for s in (x+y,y+z,z+x)):
                return x,y,z


def generate(k):
    poly = {'aaa':1,'bbb':1,'ccc':1,'':-k}
    cert = projection.discover(poly)
    point = survivor(k)
    if not cert or not point:
        raise ValueError(f'no complete projection test for {k}')
    prop,pf = projection.emit(poly,cert)
    ns = 'SignedCubes.ProjectionTrial'
    form = cert['form']
    base = expr(form,{'b':'1','a':'c'})
    args = ' '.join(f'({a})' for a in point)
    lines = [f'have test : {prop} := by',*('  '+s for s in pf.splitlines()),
             f'apply {ns}.trial {args} (by decide) (by decide)',
             'intro a b c h','have step := test a b c',
             f'rw [show (fun a b : ℤ => {expr(form)}) = (fun a b => a^3-{k}*b^3) by funext u v; ring,',
             f'    show a-(-1)*b = a+b by ring, show {base} = c^3-{k} by ring] at step',
             'apply step','rcases h with eq|div','· left; linear_combination eq','· exact .inr div']
    return dict(poly=poly,plan=cert,survivor=point),(
        f'{ns}.projection_{k}',f'{ns}.Result {k}','\n  '.join(lines))


def submit(ks,out):
    inputs,claims,goals = {},{},{}
    for k in ks:
        inputs[str(k)],claims[str(k)] = generate(k)
        goals[str(k)] = dict(status='UNKNOWN',remaining='projections admit non-solutions')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['AdynatosCatalogue','AdynatosResidues']}
    libs.update({m:ROOT/'lean'/(m+'.lean') for m in ['Jump','Dilation','Projection']})
    libs['ProjectionTrial'] = HERE/'ProjectionTrial.lean'
    return certify(inputs,out,libs,claims,goals)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    targets = json.loads((ROOT/'targets.json').read_text())
    audit = submit(targets,args.out)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for k in targets:
        print(k,'all pairs covered, false positive verified, original UNKNOWN')
