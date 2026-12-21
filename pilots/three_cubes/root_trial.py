"""Apply generated quadratic exclusions to every exact factorization."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify
import quadratic_gap


def rules():
    return {
        'rounded': {'aa':1,'at':1,'pt':-1,'r':1,'':-1},
        'factored': {'aade':1,'aeet':1,'aer':1,'ddnt':-1},
    }


def generate():
    lines = ['import QuadraticGap','set_option maxHeartbeats 0','namespace SignedCubes.RootTrial']
    inputs = {}
    for name,p in rules().items():
        cert = quadratic_gap.plan(p,axis='t')
        args = ''.join(sorted(set(''.join(p))))
        prop,proof = quadratic_gap.emit(p,args,cert)
        lines.append(f'theorem {name} : {prop} := by\n  '+proof.replace('\n','\n  '))
        inputs[name] = dict(poly=p,plan=cert)
    return inputs,'\n'.join(lines+['end SignedCubes.RootTrial',''])

def submit(ks,out):
    inputs,source = generate()
    libs = {m:ROOT/'lean'/(m+'.lean') for m in
            ['Reduction','Sieve','Rules','Descent','Spread','ExactPartition','QuadraticGap']}
    libs.update(Cone=ROOT/'Cone.lean',Product=ROOT/'Product.lean',ExactTrial=HERE/'ExactTrial.lean')
    ns = 'SignedCubes.RootTrial'
    claims,goals = {},{}
    for k in ks:
        if type(k) is not int or not 0<k<1000 or k%3:
            raise ValueError('expected positive multiples of three below 1000')
        claims[str(k)] = (f'{ns}.trial_{k}',f'{ns}.Trial {k}',
                          f'exact {ns}.trial (n:={k//3}) (by decide +kernel) (by decide) (by decide)')
        goals[str(k)] = dict(status='UNKNOWN',remaining='settle the quadratic outside the exclusions')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'GapRules.lean'
        path.write_text(source)
        libs.update(GapRules=path,RootTrial=HERE/'RootTrial.lean')
        audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for k in goals:
        print(k,'both signs, unbounded exclusion and limitation verified, UNKNOWN')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
