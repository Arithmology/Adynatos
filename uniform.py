"""Apply certified reduction to both orientations. No target is settled by a partial reduction."""
import argparse
from pathlib import Path
import sys
import json
from math import isqrt

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify,require


def cutoff(k):
    h=2
    while 2*h**2<=4*k or 115*h**3<=3456*k*k:
        h+=1
    v=isqrt(isqrt((h*h+4*k)//9))
    n=0
    while (n+1)**3<=k:
        n+=1
    return h,v,n


def submit(targets,out):
    require(targets and all(type(k)==int and k>0 for k in targets)
            and len(targets)==len(set(targets)),'expected unique positive integer targets')
    libs={m:ROOT/'lean'/(m+'.lean') for m in ['Reduction','Sieve','Rules','Gap','Cubic']}
    libs.update(Diagnostic=ROOT/'Diagnostic.lean',Family=ROOT/'Family.lean')
    claims={}
    goals={}
    for k in targets:
        h,v,n=cutoff(k)
        root=f'SignedCubes.condition_{k}'
        claims[str(k)]=(root,f'SignedCubes.AllSums {k} ∧ SignedCubes.Barrier {k}',
            f'exact SignedCubes.certify (n:={k//3}) (H:={h}) (V:={v}) (N:={n}) '
            '(by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
        goals[str(k)]=dict(status='UNKNOWN',condition=root,cutoff=h,max_abs_v=v,small_box=n,
            excluded='zero pair sum and primitive reduced F = 0 for both signs',
            open='F != 0 with the original representation constraints')
    info=certify(targets,out,libs,claims,goals)
    print(info['lean'],info['nanoda'],info['declarations'],'declarations')
    for k,row in goals.items():
        print(k,row['status'],row['condition'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--targets',type=Path,default=ROOT/'targets.json')
    parser.add_argument('--out',type=Path,default=Path('replay_uniform'))
    args=parser.parse_args()
    submit(json.loads(args.targets.read_text()),args.out)
