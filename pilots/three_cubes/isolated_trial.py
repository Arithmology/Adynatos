"""Prove variable-divisor exclusions on the signed factorization, with no bound on j."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify
import root_obstruction as roots
if __package__:
    from . import root_trial
else:
    import root_trial


def equation(k=None):
    return {'aab':3,'abb':3,'abs':6,'sss':-1,**({'k':1} if k is None else {'':k})}


def candidate(k,m,n,x,z):
    h = x**3-k
    t = x+h*z
    u = 1+z*(3*x*x+3*x*h*z+h*h*z*z)
    return n*u,m*u+t,m**3*u*u+3*m*m*u*t+3*m*t*t+h


def scales(k):
    # Choose representatives that still admit the projected root modulo 16.
    # This heuristic selects examples only. It never removes a solution.
    for q,choices in enumerate([[(1,1)],[(2,1)],[(5,2),(10,4)]],1):
        for m,n in choices:
            if k%3 or (n==4 and k%12):
                continue
            def feasible():
                for x in range(n*16):
                    for z in range(n*16):
                        b,s,Q = candidate(k,m,n,x,z)
                        if any((Q-3*n*a*(a+b+2*s))%(n*16)==0 for a in range(16)):
                            return True
                return False
            if feasible():
                yield m,n,q
                break
        else:
            raise ValueError('no supported scale for this level')


def rules():
    prop,proof = roots.project(equation(),'a')
    return f"""import IsolatedTrial
namespace SignedCubes.IsolatedTrial
set_option maxHeartbeats 0

theorem projected : {prop} := by
  {proof.replace(chr(10),chr(10)+'  ')}

def Passes (K s b : ℤ) := ∀ d r : ℤ,
  d ∣ 9*b^4+36*b^3*s+36*b^2*s^2-12*b*K+12*b*s^3-r → jacobiSym r d.natAbs ≠ -1

theorem necessary {{K s a b c : ℤ}} (sp : Split K s a b c) : Passes K s b := by
  obtain ⟨_,_,_,rfl,eq⟩ := sp
  intro d r dv
  apply projected a b K s d (by linear_combination -eq) r
  simpa only [sub_eq_add_neg,neg_mul] using dv

def Result (k : ℤ) :=
  HasSolution k ↔ ∃ K s a b c, (K=k ∨ K= -k) ∧ Split K s a b c ∧ Passes K s b

theorem result {{k : ℤ}} (plan : Pilot k) : Result k := by
  constructor
  · intro h
    obtain ⟨K,x,y,u,sg,hc⟩ := normalize plan h
    exact ⟨K,x+y-u,u-x,u-y,x+y,sg,splitCone hc,necessary (splitCone hc)⟩
  · rintro ⟨K,s,a,b,c,sg,sp,_⟩
    exact unsplit sg sp

end SignedCubes.IsolatedTrial
"""


def application(k):
    if type(k) is not int or not 0<k<1000 or k%3:
        raise ValueError('expected a positive multiple of three below 1000')
    ns = 'SignedCubes.IsolatedTrial'
    inputs,goals,proofs = [],[f'{ns}.Result {k}'],[]
    lines = []
    for K in (k,-k):
        p = equation(K)
        found = {}
        for m,n,q in scales(K):
            anchor = {'b':n,'s':0}
            plan = roots.obstruction(p,'a',anchor)
            if not plan:
                raise ValueError('no lift found')
            P,r = plan['period'],plan['residue']
            if n not in found:
                prop,pf = roots.project(p,'a',anchor)
                name = found[n] = f'lifted{len(lines)}'
                lines.append(f'have {name} : {prop} := by\n    '+pf.replace('\n','\n    '))
            goals.append(f'{ns}.Family ({K}) {m} {n} {q} {P} {r}')
            proofs += [f'· refine {ns}.family (by decide) (by decide) (by unfold {ns}.Shape; decide)',
                       '    (by decide) (by decide) (by decide) (by decide)',
                       '    (by decide) (by decide) (by decide +kernel) ?_',
                       '  intro d hd ho hr a b s eq db ds',
                       f'  exact {found[n]} a b s d (by linear_combination -eq) hd ho hr db (by simpa using ds)']
            inputs.append(dict(K=K,m=m,n=n,q=q,anchor=anchor,plan=plan))
    lines += ['refine ⟨'+','.join('?_' for _ in goals)+'⟩',
              f'· exact {ns}.result (by decide +kernel)',*proofs]
    return inputs,(f'{ns}.trial_{k}',' ∧ '.join(goals),'\n  '.join(lines))


def submit(ks,out):
    inputs,claims,goals = {},{},{}
    for k in ks:
        inputs[str(k)],claims[str(k)] = application(k)
        goals[str(k)] = dict(status='UNKNOWN',remaining='roots outside the proved exclusions')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in
            ['Reduction','Sieve','Rules','Descent','Spread','ExactPartition','QuadraticGap','RootObstruction']}
    libs.update(Cone=ROOT/'Cone.lean',Product=ROOT/'Product.lean',ExactTrial=HERE/'ExactTrial.lean')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path/'GapRules.lean').write_text(root_trial.generate()[1])
        (path/'VariableRules.lean').write_text(rules())
        libs.update(GapRules=path/'GapRules.lean',RootTrial=HERE/'RootTrial.lean',
                    IsolatedTrial=HERE/'IsolatedTrial.lean',VariableRules=path/'VariableRules.lean')
        audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for k in goals:
        print(k,'both signs, unbounded families, UNKNOWN')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
