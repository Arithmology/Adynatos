"""Generate and check the ideal-class and prime compatibility obligations."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import filtration
else:
    import filtration
from pure_order import lifts, paired_lifts, lean_rows, primes
from leanpipe import certify
local = filtration.local
BOUND = 388


def tables():
    first,second = paired_lifts(6,2,3,BOUND,36)
    lines = ['import SurfaceUnits','namespace Check.Surface','open Adynatos.Pure',
             'set_option maxHeartbeats 0','set_option maxRecDepth 100000']
    for d,bound in ((2,2),(6,8)):
        rows = lifts(d,primes(bound),20)
        lines.append(f'theorem small{d} : Covers {d} {bound} := table {lean_rows(rows)} (by decide +kernel)')
    lines += [f'def first : Rows := {lean_rows(first)}',f'def second : Rows := {lean_rows(second)}',
              f'theorem paired : pairedTable 6 2 six two 3 {BOUND} first second = true := by decide +kernel',
              'end Check.Surface']
    return '\n'.join(lines)+'\n'


def libraries(work,data):
    libs = filtration.libraries(work,data)
    for m in ('PrimeTransfer','RootGenerator','OrderAdjustment','Projected','FullPrincipal',
              'DiscrBound','IntegralStep','TowerDiscr','FrobeniusClass','InverseIdeal'):
        libs[m] = local.ROOT/'lean'/(m+'.lean')
    path = Path(work)/'SurfaceRows.lean'
    path.write_text(tables())
    libs['SurfaceRows'] = path
    libs.update({m:local.HERE/(m+'.lean') for m in (
        'CasselsSeven','SurfaceGrid','SurfaceClass','SurfaceTransfer','SurfaceReduction')})
    return libs


def claims(data):
    results = filtration.claims(data)
    s = 'Check.Surface.'
    tower = local.TOWER.replace(local.P+'Tower',s+'Tower')
    intro = 'intro K L F _ _ _ _ _ _ _ _ E'
    results['size'] = ('Check.surfaceSize',tower+f' NumberField.minkowskiNormBound F < ({BOUND}:ℝ)+1',
                       intro+f'\n  exact {s}fieldSize E')
    results['coverage'] = ('Check.surfaceCoverage',tower+
        f' Adynatos.ClassCoverage.Represents (K:=F) (fun J => {s}marked E J 0) {BOUND}',
        intro+f'\n  exact {s}cover E')
    results['transfer'] = ('Check.surfaceTransfer',"""∀ x y : Adynatos.Pure.T ℤ,
    Adynatos.Pure.N 6 x ≠ 0 → IsCoprime (Adynatos.Pure.N 6 x) 3 →
    Adynatos.Pure.Simple 6 x → Adynatos.Pure.N 6 x = Adynatos.Pure.N 2 y →
    Check.Surface.six x + Check.Surface.two y = 0""",'intro x y\n  exact Check.Surface.cancellation')
    results['casselsGuy'] = ('Check.casselsGuy','∀ x y z : ℤ, 5*x^3+9*y^3+10*z^3=12 → False',
                             'exact Check.Surface.impossible')
    return results


def run(out):
    data,count = filtration.proposed()
    with TemporaryDirectory() as work:
        return certify(dict(models=[filtration.FIRST,filtration.SECOND],filtration=data,
                            characters=count,bound=BOUND),out,libraries(work,data),claims(data),
                       dict(cubic_refutations=['casselsGuy'],route='assisted'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
