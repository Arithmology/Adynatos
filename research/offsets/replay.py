"""Search for unbounded sets of locally soluble but impossible binary slices."""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify
from examples import generate, example


@lru_cache(None)
def pairs(q):
    """Offer one nonsingular pair per representable residue at the bad primes."""
    prime = 3 if q == 9 else q
    return {(x**3+y**3)%q:(x,y) for x in range(1,q) for y in range(q) if x%prime}


@lru_cache(None)
def sums(q):
    return {((x+y)%q,(x**3+y**3)%q) for x in range(q) for y in range(q)}


def shift(k,modulus,a,limit):
    # For 0 <= t < r, both shifts put |t+j*r| at most b*r.
    for b in range(1,limit+1):
        for j in (b-1,-b):
            residual = k-(a+j)**3
            if residual%9 not in pairs(9) or residual%7 not in pairs(7):
                continue
            for m in range(1,2*b+1):
                d = m if j<0 else -m
                if m**3>4*b**3 or (d**3-4*residual)%27:
                    continue
                if any(modulus%q==0 and (d%q,residual%q) not in sums(q) for q in (7,13,5,2)):
                    continue
                break
            else:
                return (j,*pairs(9)[residual%9],*pairs(7)[residual%7])


def search(k,limit=84):
    """Split only unresolved classes. Failure to find a shift proves nothing."""
    def refine(a,modulus,factors):
        if modulus>1:
            w = shift(k,modulus,a,limit)
            if w is not None:
                return w
        if not factors:
            return None
        q = factors[0]
        children = []
        for i in range(q):
            sub = refine(a+i*modulus,modulus*q,factors[1:])
            if sub is None:
                return None
            children.append(sub)
        return children
    return refine(0,1,(63,13,5,2))


def leaves(plan,modulus=1):
    if isinstance(plan,tuple):
        yield modulus,plan[0]
    else:
        for child in plan:
            yield from leaves(child,modulus*len(plan))


def render(plan):
    if isinstance(plan,tuple):
        return '.use ⟨'+','.join(map(str,plan))+'⟩'
    return 'Adynatos.Offset.node ['+',\n'.join(map(render,plan))+']'


def claim(k,plan,witness=None):
    rows = list(leaves(plan))
    modulus = max(m for m,j in rows)
    prop = f'Adynatos.Offset.Progression {k} {modulus} ∧ Adynatos.Offset.Unbounded {k}'
    proof = (f'have h : Adynatos.Offset.Progression {k} {modulus} := by\n'
             f'    refine Adynatos.Offset.unbounded (by decide) (by decide) (by decide) ({render(plan)}) ?_\n'
             '    decide +kernel\n  ')
    if witness:
        x,y,z = witness
        prop = f'({prop}) ∧ ∃ x y z : ℤ, x^3+y^3+z^3={k}'
        proof += f'exact ⟨⟨h,h {k} (by decide)⟩,{x},{y},{z},by decide⟩'
    else:
        proof += f'exact ⟨h,h {k} (by decide)⟩'
    return (f'Checked.offset{k}',prop,proof),dict(period=3*modulus,leaves=len(rows),
        shifts=[min(j for m,j in rows),max(j for m,j in rows)],plan=plan)


def submit(targets,out):
    inputs,claims,goals = {},{},{}
    controls = {3:(-5,4,4),6:(-1,-1,2)}
    for k in [*targets,*controls]:
        plan = search(k)
        if plan is None:
            raise ValueError(f'No covering plan found for {k}')
        claims[str(k)],inputs[str(k)] = claim(k,plan,controls.get(k))
        if k not in controls:
            row = generate(k)
            inputs[str(k)]['example'] = row
            claims[f'example{k}'] = example(row,pairs)
            goals[str(k)] = dict(status='UNKNOWN',reason='Selected coordinates do not exhaust the integers')
        print(k,inputs[str(k)]['leaves'],'leaves, period',inputs[str(k)]['period'],flush=True)
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ('Forced','ForcedPrimes','FactorWindow','BinaryLocal')}
    pilot = ROOT/'pilots/three_cubes/verified'
    libs.update(Coherent=HERE.parent/'godel/Coherent.lean',Offset=HERE/'Offset.lean',
                Links=pilot/'Links.lean',LocalForms=pilot/'LocalForms.lean',Joint=HERE/'Joint.lean')
    return certify(inputs,out,libs,claims,goals)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    audit = submit(json.loads((ROOT/'targets.json').read_text()),args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']),'roots,',audit['declarations'],'declarations')
