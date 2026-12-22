"""A limitation certificate for the 71 projection, independent of solvability."""
import argparse
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import characters
else:
    import characters

from norm_shadow import cover, lean_rows
from leanpipe import certify

ROOT = characters.ROOT
HERE = Path(__file__).parent


def requests():
    for y,z in product(range(2,9,3),range(1,9,3)):
        v = (4*z+5*y,2*z+2*y,z+y)
        b = characters.times(10,(9,0,-2),v)
        yield (0,4,0),tuple(t%9 for t in b)


def witnesses(limit=64):
    return cover(2,10,15,5,9,requests(),limit)


def rows_source(rows):
    return f"""import NormShadow
namespace Check.Limit
open Adynatos.Pure Adynatos.Pure.NormShadow

def samples : List Row := {lean_rows(rows)}
theorem ok : samples.all (valid 2 10 15) := by decide +kernel
end Check.Limit
"""


def claims():
    S = 'Adynatos.Pure.'
    C = S+'CharacterPrecision.'
    P = S+'NormShadow.'
    L = 'Check.Limit.'
    common = f"""∀ (x y z : ℤ), y%3=2 → z%3=1 → """
    return {
        'ordinary': ('Check.tamePrecision',f"""∀ (p n : ℕ) (d : ℤ) (f : {S}T ℤ → ZMod 3),
    p.Prime → p ≠ 3 → {C}Law d p f → {C}Reads d p n f → {C}Reads d p 1 f""",
            'intro p n d f\n  exact '+C+'tame'),
        'wild': ('Check.wildPrecision',f"""∀ (n : ℕ) (d : ℤ) (f : {S}T ℤ → ZMod 3),
    {C}Law d 3 f → {C}Reads d 3 n f → {C}Reads d 3 2 f""",
            'intro n d f\n  exact '+C+'wild'),
        'image': ('Check.projectedImage',common+
            f'{P}Reached 2 10 15 5 9 ({S}red 5 ({L}first x)) ({S}red 9 ({L}second y z))',
            'exact '+L+'reached'),
        'predicates': ('Check.projectedTests',f"""∀ P : {S}T (ZMod 5) → {S}T (ZMod 9) → Prop,
    (∀ a b, {P}Admissible 2 10 15 a b → P ({S}red 5 a) ({S}red 9 b)) →
    {common}P ({S}red 5 ({L}first x)) ({S}red 9 ({L}second y z))""",'exact '+L+'allPredicates'),
        'characters': ('Check.projectedCharacters',f"""∀ (m n : ℕ) (f g : {S}T ℤ → ZMod 3),
    {C}Law 2 5 f → {C}Reads 2 5 m f → {C}Law 10 3 g → {C}Reads 10 3 n g →
    ∀ P : ZMod 3 → ZMod 3 → Prop,
    (∀ a b, {P}Admissible 2 10 15 a b → P (f a) (g b)) →
    {common}P (f ({L}first x)) (g ({L}second y z))""",'exact '+L+'allPowers')
    }


def libraries(work,rows):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in (
        'PureRing','PureLift','PureRule','PairedNorm','CharacterPrecision','NormShadow')}
    libs['NormValues'] = HERE/'NormValues.lean'
    libs['Projection'] = HERE/'Projection.lean'
    path = Path(work)/'ShadowRows.lean'
    path.write_text(rows_source(rows))
    libs['ShadowRows'] = path
    libs['ProjectionLimit'] = HERE/'ProjectionLimit.lean'
    return libs


def run(out):
    rows = witnesses()
    with TemporaryDirectory() as work:
        return certify(dict(requests=list(requests()),rows=rows),out,libraries(work,rows),
                       claims(),dict(method_limit=['primeC'],cubic_refutations=[]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
