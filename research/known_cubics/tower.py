"""Verify the assisted proof for a family of original integer equations."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import generators, paired
else:
    import generators
    import paired
from leanpipe import certify
from tower_bounds import claim

local = generators.local
FIELDS = [((0,0,2),5),((0,0,2),3),((0,-1,1),-2)]


def claims(cases):
    P = local.P
    results = {}
    for poly,m in FIELDS:
        row = claim(poly,m)
        results[row[0]] = row
    results['size'] = ('Check.towerSize',local.TOWER+f' {P}Linked E → {local.SIZE}',
        f'intro K L F _ _ _ _ _ _ _ _ E\n  exact {P}fieldSize E')
    results['ordinary'] = ('Check.ordinaryClasses',local.TOWER+f"""
    ∀ (I : {local.IDEAL}) {{p r : ℕ}}, p.Prime → 0 < r →
    Ideal.absNorm (I:Ideal (NumberField.RingOfIntegers F)) = p^r →
    p^r ≤ {local.BOUND} → ¬p ∣ 15 → {P}marked E I 0""",
        f'intro K L F _ _ _ _ _ _ _ _ E I p r\n  exact {P}outside E I')
    results['coverage'] = ('Check.classCoverage',
        local.TOWER+f' {P}Linked E → {P}covered E {local.BOUND}',
        f'intro K L F _ _ _ _ _ _ _ _ E link\n  exact {P}coverExcept E ({P}exceptionalCoverage E link)')
    results['family'] = ('Check.parameterFamily',f"""∀ (q : ℤ) (u : {local.PURE}T ℤ),
    q%9 = 8 → {local.PURE}N 10 u = q → 1 + {local.PURE}right u ≠ 0 →
    ∀ x y z : ℤ, 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2 → False""",
        f'intro q u hq norm conflict x y z\n  exact {P}obstruction hq norm conflict')
    for tag,statement,q,element,silent in local.parameters(cases):
        if silent:
            results[silent[0]] = silent[1]
            continue
        proof = f"""intro x y z eq
  exact {P}obstruction (x:=x) (y:=y) (z:=z)
    (q:={q}) (u:={element}) (by decide) (by decide) (by decide)
    (by simpa only [show (5:ℤ)*{q} = {5*q} by decide,
      show (4:ℤ)*{q} = {4*q} by decide] using eq)"""
        results[tag] = ('Check.'+tag,statement,proof)
    return results


def libraries(work):
    libs = generators.libraries(work)
    for m in ('IntegralStep','TowerDiscr','Projected','InverseIdeal','CubicWitness','CubicBuild'):
        libs[m] = local.ROOT/'lean'/(m+'.lean')
    libs['Grid'] = local.HERE/'Grid.lean'
    libs['Small'] = Path(work)/'Small.lean'
    libs['Small'].write_text(paired.table_source())
    libs['Outside'] = local.HERE/'Outside.lean'
    libs['Exceptional'] = local.HERE/'Exceptional.lean'
    libs['LinkedFields'] = local.HERE/'LinkedFields.lean'
    return libs


def run(out, cases=None):
    if cases is None:
        cases = json.loads((local.HERE/'cases.json').read_text())
    with TemporaryDirectory() as work:
        libs = libraries(work)
        libs['PrimeApplication'] = local.HERE/'PrimeApplication.lean'
        roots = claims(cases)
        closed = [tag for tag in cases if tag in roots and roots[tag][1]==cases[tag]]
        return certify(dict(cases=cases,fields=FIELDS),out,libs,roots,
                       dict(cubic_refutations=closed,route='assisted',silent=[
                           tag for tag in cases if tag+'Silent' in roots]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
