"""Apply primitive factor allocation to each cyclic choice of a pair."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify, require
import exhaustive
import jump


def plan(k):
    factors = exhaustive.primitive_split({'uuu':1,'vvv':1})
    if not factors or k<=0:
        return None
    t = [i for i in range(3) if (3*i**3-k)%9==0]
    if len(t)!=1 or not t[0]:
        return None
    b = 0
    while (b+2)**3<=k:
        if k%(b+2)**3==0:
            return None
        b += 1
    # Substitute the exceptional branches into the original polynomial.
    f = {'aaa':2,'bbb':1,'':-k}
    exceptions = []
    for value in [{'a':1},{'':1,'a':-1},{'':-1,'a':-1}]:
        poly = jump.substitute(f,{'b':value})
        m = exhaustive.residue(poly,'a')
        if not m:
            return None
        exceptions.append(dict(rule='residue',poly=poly,m=m,closed=True))
    return dict(target=k,content_bound=b,residue=t[0],factors=factors,exceptions=exceptions)


def claim(row):
    k,t,b = row['target'],row['residue'],row['content_bound']
    f = row['factors']
    lines = [f'apply SignedCubes.properCover (t:={t}) (by decide) (by decide +kernel)',
             '· intro g hg dv',f'  exact Adynatos.Coverage.unitContent (b:={b})',
             '    (by decide) (by decide) (by decide +kernel) hg dv']
    for case in row['exceptions']:
        lines += ['· intro a h',f'  have eq0 : {exhaustive.equation(case["poly"])} := by linear_combination h']
        lines += ['  '+s for s in exhaustive.certificate(case,0)]
    lines += ['· intro u v prim cop',
              f'  exact Adynatos.Coverage.separate (r:={f["r"]}) (n:={f["n"]})',
              f'    (C:={f["c"]}) (T:={jump.expr(f["t"])}) prim (by ring) (by ring) cop']
    return f'SignedCubes.proper_{k}',f'SignedCubes.ProperCover {k}','\n  '.join(lines)


def submit(ks,out):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['AdynatosCatalogue','AdynatosResidues']}
    libs.update({m:ROOT/'lean'/(m+'.lean') for m in
                 ['Jump','Quotient','Exhaustive','Tangent','TangentCover','Patterns','CoprimeCases','Forced','ForcedPrimes']})
    libs['Primitive'] = Path(__file__).with_name('Primitive.lean')
    rows,claims,goals = {},{},{}
    for k in ks:
        row = plan(k)
        require(row,f'unresolved exception for {k}')
        rows[str(k)] = row
        claims[str(k)] = claim(row)
        goals[str(k)] = dict(status='UNKNOWN',reason='proper coprime factorizations remain possible')
    audit = certify(rows,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
