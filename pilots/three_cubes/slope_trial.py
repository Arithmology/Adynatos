"""Apply symbolic spacing to the signed cubes. Keep every quotient free."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from jump import substitute
from leanpipe import certify
import root_spacing


SLOPES = [(1,1),(2,1),(5,2)]


def polynomial(m,n):
    # R=j*b, y=n²*j*a. Lean checks the change of variables, even at j=0.
    form = {'yy':3,'ry':3*n*(n+2*m),'jty':6*n,'rr':-n*m**3,
            'jrt':-3*n*m*m,'jjtt':-3*n*m,'jjj':-n}
    return substitute(form,{'r':{'ttt':1,'k':-n**3}})


def generate():
    lines = ['import SlopeTrial','set_option maxHeartbeats 0',
             'namespace SignedCubes.SlopeTrial','open Adynatos.RootSpacing']
    inputs,goals,proofs = {},[],[]
    for i,(m,n) in enumerate(SLOPES):
        p = polynomial(m,n)
        cert = root_spacing.plan(p)
        prop,proof = root_spacing.emit(p,cert)
        lines.append(f'theorem spacing{i} : {prop} := by\n  {proof}')
        start,weight = root_spacing.bounds(cert)
        args = f'(Hit {m} {n} k j) {start} {weight}'
        goals.append(f'(Spaced {args} ∧ Windows {args})')
        proofs += ['  · apply Spaced.withWindows',f'    apply (spacing{i} j k).mono','    intro t ht',
                   '    obtain ⟨y,e⟩ := reduce ht','    refine ⟨y,?_⟩',
                   '    unfold residual at e','    dsimp only at e','    linear_combination e']
        inputs[f'{m}/{n}'] = dict(poly=p,plan=cert)
    lines += ['def Bounds (k : ℤ) := ∀ j : ℤ,','  '+' ∧\n  '.join(goals),
              'theorem bounds (k : ℤ) : Bounds k := by','  intro j',
              '  refine ⟨'+','.join('?_' for _ in goals)+'⟩',*proofs,
              'def Trial (k : ℤ) :=',
              '  (HasSolution k ↔ ∃ K s a b c, (K=k ∨ K= -k) ∧ Split K s a b c) ∧',
              '  Covered k ∧ Bounds k ∧ Bounds (-k)',
              'theorem trial {k : ℤ} (plan : Pilot k) : Trial k :=',
              '  ⟨complete plan,covered k,bounds k,bounds (-k)⟩',
              'end SignedCubes.SlopeTrial','']
    return inputs,'\n'.join(lines)


def submit(ks,out):
    inputs,source = generate()
    libs = {m:ROOT/'lean'/(m+'.lean') for m in
            ['Reduction','Sieve','Rules','Descent','Spread','RootSpacing']}
    libs.update(Cone=ROOT/'Cone.lean',Product=ROOT/'Product.lean',SlopeTrial=HERE/'SlopeTrial.lean')
    ns = 'SignedCubes.SlopeTrial'
    claims,goals = {},{}
    for k in ks:
        if type(k) is not int or not 0<k<1000:
            raise ValueError('expected positive levels below 1000')
        claims[str(k)] = (f'{ns}.trial_{k}',f'{ns}.Trial {k}',f'exact {ns}.trial (by decide +kernel)')
        goals[str(k)] = dict(status='UNKNOWN',remaining='isolated roots and varying quotients')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'SlopeRules.lean'
        path.write_text(source)
        libs.update(SlopeRules=path)
        audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for k in goals:
        print(k,'both signs, all quotients, spacing only, UNKNOWN')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
