"""Certify the paired witnesses and control results with the existing Adynatos pipeline."""
import json
from pathlib import Path
import shutil
import sys
import tempfile

root = Path(__file__).resolve().parent
app = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root.parents[1]
sys.path.insert(0,str(app/'engine'))
from leanpipe import publish, replay, require, write_json

out = root / (sys.argv[2] if len(sys.argv)>2 else 'verified')
require(not out.exists(), 'Choose a new directory')
points = json.loads((root/'points.json').read_text())
require(list(map(int,points)) == [114,390,627,633,732,921,975], 'Target mismatch')
source = 'import CubesTrial\nopen ThreeCubes\nset_option maxHeartbeats 3000000\n'
rows = {}

def add(name,statement,proof):
    global source
    source += f'\ntheorem {name} : {statement} :=\n  {proof}\n#print axioms {name}\n'
    rows[name] = dict(status='PROVED',theorem=name,statement=statement)

for target, pair in points.items():
    k = int(target)
    n = k//3
    (d,x,y,z,t,a,b),(e,X,Y,Z,T,A,B) = pair
    for D,i,j,l,s,u,v in pair:
        require(i**3+j**3+l**3 == k*D**3 and [i,j,l]==[3*s+u,3*s+v,-3*s-u-v], 'Invalid point')
    add('simultaneous_'+target,f'Passes {k} {n}',
        f'simultaneous (by decide : ({k}:ℤ) = 3*{n}) (by decide : Nat.Coprime {d} {e})\n'
        f'    (x := {t}) (y := {a}) (z := {b}) (X := {T}) (Y := {A}) (Z := {B})\n'
        '    (by decide +kernel) (by decide +kernel)')
for k in (4,5):
    add(f'impossible_{k}', f'∀ x y z : ℤ, x^3+y^3+z^3={k} → False',f'obstruction {k} (by decide)')
for k,(x,y,z) in {3:(1,1,1),6:(2,-1,-1),42:(-80538738812075974,80435758145817515,12602123297335631)}.items():
    add(f'represented_{k}', f'∃ x y z : ℤ, x^3+y^3+z^3={k}',f'⟨{x},{y},{z},by decide +kernel⟩')
with tempfile.TemporaryDirectory(dir=root) as tmp:
    src=Path(tmp)
    shutil.copyfile(root/'links'/'Claims.lean',src/'Links.lean')
    for f in ('LocalForms.lean','CubesTrial.lean','points.json'):
        loc = root/f if (root/f).is_file() else root/'verified'/f
        shutil.copyfile(loc,src/f)
    (src/'Claims.lean').write_text(source)
    audit=replay(src,[],list(rows),True,libraries=['Links','LocalForms','CubesTrial'])
    audit.update(results=rows,scope='Seven simultaneous modular solvability theorems and five controls')
    write_json(src/'audit.json',audit)
    print(audit['declarations'],'declarations checked')
    publish(src,out)
