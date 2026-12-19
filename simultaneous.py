"""Generate and independently verify the exact three-factor reduction."""
from pathlib import Path
import argparse
import sys
import json

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify,require


def submit(targets,out):
    require(targets and all(type(k)==int and 0<k<1000 for k in targets)
            and len(targets)==len(set(targets)),'expected distinct positive targets below 1000')
    libs={m:ROOT/'lean'/(m+'.lean') for m in ['Reduction','Sieve','Rules','Descent','Spread']}
    libs.update(Cone=ROOT/'Cone.lean',Product=ROOT/'Product.lean',Limit=ROOT/'Limit.lean')
    claims={}
    goals={}
    for k in targets:
        root=f'SignedCubes.simultaneous_{k}'
        claims[str(k)]=(root,f'SignedCubes.FullResult {k} ∧ SignedCubes.ProjectionOpen {k}',
            'exact ⟨SignedCubes.certified (by decide +kernel) (by decide +kernel) (by decide +kernel), '
            f'SignedCubes.projection (n:={k//3}) (by decide) (by decide)⟩')
        goals[str(k)]=dict(status='UNKNOWN',condition=root,
            excluded='all s <= 204 and every N = m * p^e with 51*m^2 <= s or m <= 2',
            open='positive factors a,b,c with c=a+b+2*s, 3*a*b*c=s^3-K, and the proved restrictions',
            definitions='s = abs(x+y+z), N = abs((x+y)*(y+z)*(z+x)), K = k or -k')
    claims['descent']=('SignedCubes.minimality','SignedCubes.DescentRule','exact SignedCubes.descentRule')
    audit=certify(targets,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for k,row in goals.items():
        print(k,row['status'],row['condition'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--targets',type=Path,default=ROOT/'targets.json')
    parser.add_argument('--out',type=Path,default=Path('replay_simultaneous'))
    args=parser.parse_args()
    submit(json.loads(args.targets.read_text()),args.out)
