"""Reconstruct the exact affine images and check separate relaxations at 71."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import shadows
else:
    import shadows
from affine_image import discover
from leanpipe import certify
from norm_shadow import lean_rows, primitive

# Each entry supplies two signed triples. The checker recomputes both norms,
# both shape tests, every residue and the primitive adjugate certificate.
LEFT = (
    ((-15500, -1, 0), (36072, 49473, -30751)),
    ((-11240, -1, 0), (-8058, 14043, -4918)),
    ((-6980, -1, 0), (37692, 17901, -16435)),
    ((-3785, -1, 0), (3837, 1176, -1486)),
    ((-1655, -1, 0), (-47403, 16155, 2714)),
    ((475, -1, 0), (-15303, -19194, 12206)),
    ((475, -1, 0), (26517, 23811, -16765)),
    ((14320, -1, 0), (34572, 5649, -9949)),
    ((24970, -1, 0), (20292, 8481, -7075)),
)

RIGHT = (
    ((185, 354, 360), (-1263, -6, 281)),
    ((245, 219, -390), (-633, -42, 143)),
    ((275, 174, 180), (147, 24, -34)),
    ((275, 299, -250), (-603, 54, 131)),
    ((335, -321, 285), (-1653, -12, 368)),
    ((355, -316, 360), (387, 252, -100)),
    ((365, 279, 255), (-63, 54, 11)),
    ((385, 74, 30), (57, 168, -22)),
    ((395, 344, -235), (807, 84, -184)),
)


def images():
    models = {
        'first': (((5,),(0,),(0,)),(0,-1,0)),
        'surfaceFirst': (((-3,),(7,),(-3,)),(-4,4,-1)),
        'surfaceSecond': (((1,1),(0,-1),(0,1)),(0,0,0)),
    }
    for label,u in [('at17',(-3,1,0)),('at53',(3,-2,0)),('second',(9,0,-2))]:
        cols = [shadows.characters.times(10,u,c) for c in ((5,2,1),(4,2,1))]
        models[label] = tuple(zip(*cols,strict=True)),(0,0,0)
    return {key:discover(*model) for key,model in models.items()}


def source(models,left=LEFT,right=RIGHT):
    text = ['import ProjectionLimit','namespace Check.Limit',
            'open Adynatos.Pure Adynatos.Pure.NormShadow']
    for name,model in models.items():
        claim,proof = model.lean()
        text += [f'theorem {name}Image : {claim} := by','  '+proof.replace('\n','\n  ')]
    for key in ('first','second'):
        guard = models[key].guard(['v.a','v.b','v.c'])
        text.append(f'def {key}Test (v : T ℤ) := decide ({guard})')
    for key,data in [('left',left),('right',right)]:
        rows = [(x,y,primitive(2,x)) for x,y in data]
        text.append(f'def {key}Table : List Row := {lean_rows(rows)}')
    return '\n'.join(text+['end Check.Limit',''])


def claims(models):
    result = {k:('Check.image'+k.capitalize(),v.lean()[0],'exact Check.Limit.'+k+'Image')
              for k,v in models.items()}
    T = 'Adynatos.Pure.T'
    S = 'Adynatos.Pure.NormShadow.Admissible 2 10 15'
    C = 'Check.Limit.'
    R = 'Adynatos.Pure.red'
    out = f'({R} 5 ({C}first x)) ({R} 9 ({C}second y z))'
    result['simultaneous'] = ('Check.simultaneousImages',f"""
    (∃ x y z : ℤ, 125*x^3+355*y^3+284*z^3=2) ↔
    ∃ a b : {T} ℤ, (5 ∣ a.a ∧ 1+a.b = 0 ∧ a.c = 0) ∧
      4*b.a+b.b+18*b.c = 0 ∧ Adynatos.Pure.N 2 a = Adynatos.Pure.N 10 b""",
        'simpa only [Check.Limit.firstTest,Check.Limit.secondTest,decide_eq_true_eq] using Check.Limit.exactCubic')
    result['independent'] = ('Check.independentImages',f"""
    ∀ (side : Bool) (x y z : ℤ), y%3=2 → z%3=1 →
    ∃ a b, {S} a b ∧ {C}apart side a b ∧
      {R} 5 a = {R} 5 ({C}first x) ∧ {R} 9 b = {R} 9 ({C}second y z)""",
        'exact Check.Limit.independent')
    result['separate'] = ('Check.separateTests',f"""
    ∀ P Q : {T} (ZMod 5) → {T} (ZMod 9) → Prop,
      (∀ a b, {S} a b → (∃ x, a = {C}first x) → P ({R} 5 a) ({R} 9 b)) →
      (∀ a b, {S} a b → (∃ y z, b = {C}second y z) → Q ({R} 5 a) ({R} 9 b)) →
      ∀ x y z : ℤ, y%3=2 → z%3=1 → P {out} ∧ Q {out}""",
        'exact Check.Limit.separate')
    return result


def libraries(work,models,left=LEFT,right=RIGHT):
    libs = shadows.libraries(work,shadows.witnesses())
    path = Path(work)/'ImageRows.lean'
    path.write_text(source(models,left,right))
    libs['ImageRows'] = path
    libs['OneSide'] = shadows.HERE/'OneSide.lean'
    return libs


def run(out):
    models = images()
    inputs = {k:dict(matrix=v.matrix,offset=v.offset) for k,v in models.items()}
    with TemporaryDirectory() as work:
        return certify(dict(models=inputs,left=LEFT,right=RIGHT),out,libraries(work,models),
                       claims(models),dict(method_limit=['primeC'],cubic_refutations=[]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
