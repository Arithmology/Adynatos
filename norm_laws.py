"""Checked arithmetic available to theorem search, independent of the input.

Each entry proves cancellation for arbitrary pairs of elements in the indicated
orders. The Python functions merely shortlist substitutions. Lean checks the
actual character computation on the complete residue space.
"""
from pathlib import Path
from paired_forms import Law


def plane(a,b,c):
    x,y = (a+c)%5,(b+2*c)%5
    return 0 if y==0 or (x+y)%5==0 else (1 if x==0 or x==y else 2)


def derivative(a,b,c):
    return (a+b+c)*(b-c)%3


def six(a,b,c):
    return (a*(b-c)-b*b)%3


def two(a,b,c):
    u = pow(a-b+c,5,9)
    i,j = (b-2*c)*u%9,c*u%3
    return (i//3+((0,0,2),(2,1,2),(1,1,0))[i%3][j])%3


LAWS = (
    Law(2,10,15,15,plane,derivative,'Adynatos.Pure.plainLaw','PairTen'),
    Law(6,2,3,9,six,two,'Adynatos.Pure.wildLaw','PairSix'),
)


def libraries(work,requested):
    """Build only the arithmetic prerequisites of the requested laws."""
    requested = set(requested)
    if not requested.issubset({law.module for law in LAWS}):
        raise ValueError('unknown field law')
    from research.known_cubics import tower,surface_global
    here = Path(__file__).resolve().parent
    sources = {}
    if 'PairTen' in requested:
        sources.update(tower.libraries(work))
    if 'PairSix' in requested:
        data,_ = surface_global.filtration.proposed()
        sources.update(surface_global.libraries(work,data))
    sources['PairLaw'] = here/'lean'/'PairLaw.lean'
    for name in sorted(requested):
        sources[name] = here/'research'/'known_cubics'/(name+'.lean')
    # Only follow imports reachable from a general cancellation theorem.
    needed = {}
    def include(name):
        if name in needed:
            return
        path = sources[name]
        for line in path.read_text().splitlines():
            if line.startswith('import ') and not line.startswith('import Mathlib.'):
                include(line.split()[1])
        needed[name] = path
    for name in sorted(requested):
        include(name)
    return needed
