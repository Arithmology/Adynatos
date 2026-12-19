"""Standalone application. Only this file knows which pair sums to test."""
import argparse
from pathlib import Path
import sys
import json
import shutil

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import export


class FixedPairs:
    def __init__(self,source):
        self.pairs=json.loads(Path(source).read_text())
        if not self.pairs or not all(k==str(int(k)) and int(k)>0 and type(d)==int and d!=0
                                     for k,d in self.pairs.items()):
            raise ValueError('Expected positive integer keys with signed nonzero pair sums')

    def inputs(self):
        return {k:dict(kind='power',a=3*abs(d),b=abs(d)**3-4*(1 if d>0 else -1)*int(k),
                       c=4,n=3) for k,d in self.pairs.items()}

    def setup(self,path):
        shutil.copyfile(ROOT/'Pair.lean',path/'Pair.lean')
        return ['Pair']

    def bind(self,key,p,prop,proof):
        d=self.pairs[key]
        return (f'SignedCubes.excluded_{key}',
                f'∀ x y z : ℤ, x + y = ({d}) → x^3+y^3+z^3 ≠ {key}',
                f'pairReduction (σ:=({1 if d>0 else -1})) (by decide +kernel) ({proof})')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs',type=Path,default=ROOT/'pairs.json')
    parser.add_argument('--out',type=Path,default=Path('replay'))
    parser.add_argument('--lean-only',action='store_true',help='Omit the independent Nanoda replay')
    args=parser.parse_args()
    app=FixedPairs(args.pairs)
    rows=export(app.inputs(),args.out,not args.lean_only,app)
    if any(r['status']!='IMPOSSIBLE' for r in rows.values()):
        sys.exit('One or more requested exclusions remain unknown')
    print('All fixed-pair exclusions verified.')
