"""Replay method limits and controls, keeping the seven equation goals open."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PILOT = ROOT/'pilots/three_cubes'
sys.path.insert(0,str(ROOT/'engine'))
from integrality import emit, plan
from leanpipe import certify


def growth_step(path):
    # Generate the independent exact contradiction used by Cases.separate.
    poly = {'aab':1,'b':2,'aaaa':-1,'aa':-2,'':-1}
    prop,proof = emit(poly,'ab',plan(poly))
    path.write_text('import Links\nimport Integrality\nset_option maxHeartbeats 0\n'
                    f'theorem AdynatosStep0 : {prop} := by\n  '+proof.replace('\n','\n  ')+'\n')


def cubic(k,point,witness=None):
    d,x,y,z = point
    if x%d == 0:
        x,y = y,x
    rule = f'Godel.patch (k:={k}) {d} ({x}) ({y}) ({z}) (by decide) (by decide) (by decide)'
    proof = f'have h := {rule}\n  '
    if witness is None:
        prop = f'Godel.Boundary {k} ∧ Godel.DenseFailure {k} ∧ Godel.ObserverResult {k}'
        proof += f'exact ⟨Godel.boundary simultaneous_{k},h,Godel.observer h⟩'
    else:
        a,b,c = witness
        prop = f'Godel.Actual {k} ∧ Godel.DenseFailure {k} ∧ ¬ Godel.Recognizes (Godel.cubicTest {k}) Godel.coords'
        proof += f'have p : Godel.Actual {k} := ⟨{a},{b},{c},by decide⟩\n  '
        proof += 'exact ⟨p,h,fun r => (Godel.observer h).2.mp r p⟩'
    return f'Checked.limit{k}',prop,proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    targets = json.loads((ROOT/'targets.json').read_text())
    points = json.loads((PILOT/'points.json').read_text())
    selected = {str(k):points[str(k)][0][:4] for k in targets}
    claims = {str(k):cubic(k,selected[str(k)]) for k in targets}
    claims['3'] = cubic(3,(3,10,-18,17),(1,1,1))
    claims['6'] = cubic(6,(2,31,-26,-23),(2,-1,-1))
    claims['4'] = ('Checked.detectable',
        'Godel.Refutes (Godel.cubicTest 4) Godel.coords ∧ ¬ Godel.Actual 4',
        'exact Godel.cannotPass')
    claims['growth'] = ('Checked.separation',
        '(∃ v, Godel.Model Godel.growth Godel.pair v) ∧ ¬ Godel.Refutes Godel.growth Godel.pair ∧ '
        '¬ Godel.Liftable Godel.growth Godel.pair ∧ Godel.Recognizes Godel.growth Godel.pair ∧ '
        '(∀ t y : ℤ, (t^2+2)*y=t^4+2*t^2+1 → False)',
        'exact ⟨Godel.separate.1,Godel.noLift.1,Godel.noLift.2,'
        'Godel.rejectAll Godel.noLift.2,Godel.separate.2.2⟩')
    goals = {str(k):dict(status='UNKNOWN',reason='Existence of a lifting family is open')
             for k in targets}
    libs = {m:PILOT/'verified'/(m+'.lean') for m in ['Links','LocalForms','CubesTrial']}
    with tempfile.TemporaryDirectory() as tmp:
        step = Path(tmp)/'Steps.lean'
        growth_step(step)
        libs.update(LocalSeven=PILOT/'verified/Claims.lean',Integrality=ROOT/'lean/Integrality.lean',
                    ScaleWitness=PILOT/'ScaleWitness.lean',Steps=step)
        for mod in ['Coherent','Observer','Cases','Scope','Density']:
            libs[mod] = HERE/(mod+'.lean')
        audit = certify(dict(targets=targets,points=selected),args.out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],len(audit['roots']),'roots,',len(goals),'open goals')


if __name__ == '__main__':
    main()
