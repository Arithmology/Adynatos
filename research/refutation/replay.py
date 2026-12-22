"""Run one exhaustive refutation engine against independently stated theorems."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
import cases
import finite_rules
import product_rules
from leanpipe import certify
from refutation import counts,render


def bridge(name,code):
    if name=='schur14':
        return ('∀ f : ℕ → Fin 3, ∃ a b : ℕ, 0<a ∧ 0<b ∧ a+b≤14 ∧ f a=f b ∧ f b=f (a+b)',
                f'exact Trials.schur (n:=14) {code} (by decide +kernel)')
    if name=='groetzsch3':
        return ('∀ f : ℕ → Fin 3, ∃ e ∈ Trials.graph, f e.1=f e.2',
                f'exact Trials.coloring {code} (by decide +kernel)')
    if name=='petersen':
        return ('∀ f : ℕ → Fin 2, ¬ ∀ i < 10, ((Trials.incident Trials.petersen i).map '
                '(Adynatos.Refutation.values f)).sum % 2=Trials.charge i',
                f'exact Trials.parity {code} (by decide +kernel)')
    if name=='board':
        return ('∀ f : ℕ → Fin 2, ¬ ∀ i ∈ Trials.cells 5 7, '
                '((Trials.incident (Trials.placements 5 7) i).map (Adynatos.Refutation.values f)).sum=1',
                f'exact Trials.tiling (n:=5) (hole:=7) {code} (by decide +kernel)')
    if name=='geometry':
        vectors,sets = cases.frames()
        return ('∀ f : Trials.Vec → Fin 2, ¬ ∀ l : List Trials.Vec, Trials.frame l=true → '
                '(l.map (Trials.valuesVec f)).sum=1',
                f'let rays : List Trials.Vec := {vectors}\n'
                f'  exact Trials.geometry (fun i => rays[i]?.getD (0,0,0,0)) {sets} '
                f'(by decide +kernel) {code} (by decide +kernel)')
    raise ValueError(f'Unexpected candidate on control {name}')


def submit(targets,out,B=48):
    claims,goals,inputs = {},{},{}
    def record(name,r,**data):
        splits,leaves = counts(r.tree)
        inputs[name] = dict(data,probes=r.probes,splits=splits,leaves=leaves,reused=r.reused,pruned=r.pruned,outcome=r.reason)
        if r.tree is None:
            goals[name] = dict(status='UNKNOWN',reason=r.reason)
            return None
        return render(r.tree)

    for name,(width,tests) in cases.finite().items():
        result = finite_rules.attempt(width,tests)
        code = record(name,result,width=width,tests=tests)
        if code:
            claims[name] = ('Checked.'+name,*bridge(name,code))

    for name,s,p in [('factors',42,367567200),('equalFactors',30,1000)]:
        d,r = product_rules.attempt(1,lambda _:s,lambda _:p,[0])
        code = record(name,r,total=s,product=p,D=d)
        if code:
            claims[name] = ('Checked.'+name,f'∀ a b c : ℤ, a+b+c={s} → a*b*c≠{p}',
                f'exact Adynatos.Refutation.Product.fixed (s:={s}) (p:={p}) (D:={d}) (by decide +kernel) '
                f'{code} (by decide +kernel)')

    for k in [*targets,3,6,4,5]:
        def proof(m,keep,tree):
            return (f'Trials.project (k:={k}) (m:={m}) (by decide) {keep} '
                    f'{render(tree)} (by decide +kernel)')
        guards = product_rules.projections(3,lambda t:2*t,lambda t:t**3-k,range(2,10))
        if guards and not guards[0][1]:
            m,keep,tree = guards[0]
            name = f'class{k}'
            inputs[name] = dict(k=k,modulus=m,projection=counts(tree))
            claims[name] = ('Checked.'+name,
                f'∀ l : ℤ, l ≡ {k} [ZMOD {m}] → ∀ x y z : ℤ, x^3+y^3+z^3≠l',
                f'exact Trials.unrestricted ({proof(m,keep,tree)})')
            continue
        bound = 2 if k in (3,6) else B
        d,r = product_rules.attempt(3,lambda t:2*t,lambda t:t**3-k,range(-bound,bound+1))
        name = f'window{k}'
        code = record(name,r,k=k,bound=bound,D=d)
        if code:
            filters = [(m,keep) for m,keep,_ in guards]
            inputs[name].update(guards=filters,projections=[counts(tree) for _,_,tree in guards])
            steps = ''.join(f'    refine Trials.add ({proof(*g)} {k} (Int.ModEq.refl _)) ?_\n'
                            for g in guards)
            claims[name] = ('Checked.'+name,f'Trials.Residual {k} {bound} {filters}',
                f'apply Trials.reduce\n  ·\n{steps}    simp\n'
                f'  exact Trials.window (k:={k}) (B:={bound}) (D:={d}) (by decide +kernel) '
                f'{code} (by decide +kernel)')
        if k in targets:
            reason = f'Open |t| > {bound}, (m, allowed t % m) = {filters}, t=x+y+z' if code else r.reason
            goals[str(k)] = dict(status='UNKNOWN',reason=reason)
    claims['outside'] = ('Checked.outside','(1:ℤ)^3+1^3+1^3=3 ∧ (2:ℤ) < |1+1+1|','decide')
    claims['inside'] = ('Checked.inside','(-1:ℤ)^3+(-1)^3+2^3=6 ∧ |(-1:ℤ)+(-1)+2|≤2','decide')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['Refutation','FiniteRules','ProductRules','ProjectionRules']}
    libs['Bridges'] = HERE/'Bridges.lean'
    local = ROOT/'pilots/three_cubes/verified'
    libs.update({m:local/(m+'.lean') for m in ['Links','LocalForms','CubesTrial']})
    libs.update(LocalSeven=local/'Claims.lean',Limit=HERE/'Limit.lean')
    for k in targets:
        claims[f'limit{k}'] = (f'Checked.limit{k}',f'Trials.Limit {k}',
                               f'exact Trials.limit simultaneous_{k}')
    return certify(inputs,out,libs,claims,goals)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    audit = submit(json.loads((ROOT/'targets.json').read_text()),args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']),'roots,',audit['declarations'],'declarations')
