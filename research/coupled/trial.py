"""Replay the source reductions, moving square gaps and their exact scope."""
import argparse
import json
from pathlib import Path
import sys
from textwrap import indent

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
import coupled
import cubic_lift
import reductions
from leanpipe import certify


def expansion(q,s,r):
    prop,proof = coupled.emit_moving(q,s,r)
    return f"""have move : {prop} := by
{indent(proof,'  ')}
intro u t n h
obtain ⟨z,e,w,sq⟩ := move u t n (by convert h using 1 <;> ring)
exact ⟨z,by linear_combination e,w,by linear_combination sq⟩"""


def source(k):
    poly = {'aaa':1,'bbb':1,'ccc':1,'':-k}
    cert = reductions.plan(poly)
    f = cert['frame']
    q,s,r = f['scale'],f['total'],f['rhs']
    if (q,s,r,cert.get('band'))!=(3,[0,2],[-k,0,0,1],[11,32]):
        raise ValueError('window comparison does not match the discovered form')
    B = cert['B']
    prop,pf = reductions.emit(poly,'abc',cert)
    goals = [f'Windows.Remaining ({j}) {B}' for j in (k,-k)]
    statement = f'∀ a b c : ℤ, a^3+b^3+c^3={k} → '+ ' ∨ '.join(goals)
    proof = f"""have reduce : {prop} := by
{indent(pf,'  ')}
intro a b c e
rcases reduce a b c (by linear_combination e) with ⟨w,hw,_,h⟩|⟨w,hw,_,h⟩"""
    plans = []
    for side,j in (('left',k),('right',-k)):
        num = [-j,*r[1:]]
        plans.append(coupled.moving(q,s,num))
        proof += f"""
· {side}
  apply Windows.restrict (h:={B+1}+w) ?_ (by omega) (by convert h using 1 <;> ring)
{indent(expansion(q,s,num),'  ')}"""
    return statement,proof,goals,dict(poly=poly,frame=f,bound=B,plans=plans)


def local(k):
    for c in range(1,9):
        z,r = divmod(k,3*c*c)
        if r:
            continue
        lift = cubic_lift.emit(-9*c,6*c,z,c)
        if lift:
            prop = f'Windows.Both {k} ∧ Windows.Both (-{k})'
            proof = f"""apply Windows.signs (c:={c}) (z:={z}) (by decide) (by decide)
change ∀ m : ℕ, 0<m → Adynatos.CubicImage.Has ({-9*c}) {6*c} {z} {c} m
{lift}"""
            return prop,proof,dict(c=c,z=z)
    raise ValueError('no local certificate')


def submit(targets,out):
    inputs,claims,obligations = {},{},{}
    def add(tag,statement,proof):
        claims[tag] = ('Checked.'+tag,statement,proof.replace('\n','\n  '))
    for name,lhs in [('variable','4*(t^2+1)*v*(v+1)-(t^3+8*t-1)'),
                     ('quartic','4*(t^2+1)*v*(v+t)-(t^2+1)*(t^4+14*t^2+1)')]:
        add(name+'Local',f'Controls.Local (fun t v => {lhs})',f'exact Controls.{name}Local')
    for k in targets:
        statement,proof,remaining,record = source(k)
        add(f'source{k}',statement,proof)
        for tag,j in zip(('pos','neg'),(k,-k)):
            add(f'gap{tag}{k}',f'∀ h u : ℤ, 0<u → Windows.Inside ({j}) h u → '
                f'Adynatos.Coupled.Joint (3*u) (2*h+u) (h^3-({j})) → False',
                'intro h u hu inside joint\napply Windows.excluded ?_ hu inside joint\n'+
                expansion(3,[0,2],[-j,0,0,1]))
        statement,proof,record['local'] = local(k)
        add(f'limit{k}',statement,proof)
        inputs[str(k)] = record
        obligations[str(k)] = [f'¬ ({g})' for g in remaining]
    modules = [*reductions.MODULES,'FactorBand','Integrality','Coupled','CubicImage','LiftDigits','CubicLift']
    libs = {m:ROOT/'lean'/(m+'.lean') for m in modules}
    pilot = ROOT/'pilots/three_cubes/verified'
    libs.update({m:pilot/(m+'.lean') for m in ['Links','LocalForms']})
    libs.update({m:HERE/(m+'.lean') for m in ['Controls','Windows','Survivors']})
    return certify(inputs,out,libs,claims,obligations)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    audit = submit(json.loads((ROOT/'targets.json').read_text()),args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']))
