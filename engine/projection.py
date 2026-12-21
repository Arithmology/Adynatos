"""Project a ternary equation to a necessary bound at every rational slope."""
from itertools import permutations

import dilation
from exhaustive import divided_difference, variables
from jump import expr, substitute


def discover(poly):
    """Look for P(x,y,z) = (x-c*y)*Q + f(z) with no rational root of f."""
    if variables(poly)!='abc' or max(map(len,poly))>8:
        return
    for x,y,z in permutations('abc'):
        for c in (-1,1,-2,2):
            f = {y:c}
            r = substitute(poly,{x:f})
            if variables(r)!=z or '' not in r:
                continue
            degree = max(map(len,r))
            form = {'a'*len(t)+'b'*(degree-len(t)):v for t,v in r.items()}
            for prime in (2,3,5,7):
                plan = dilation.chain(form,'ab',prime)
                if (plan['closed'] and min(plan['scale'].values())>1
                        and not any(plan['shift'].values())):
                    return dict(x=x,y=y,z=z,c=c,degree=degree,form=form,
                                quotient=divided_difference(poly,x,f),descent=plan)


def emit(poly,cert):
    if not cert or cert!=discover(poly):
        raise ValueError('incorrect projection certificate')
    x,y,z,c = (cert[k] for k in ('x','y','z','c'))
    form,e = cert['form'],cert['degree']-1
    s = f'({x}-({c})*{y})'
    base = expr(form,{'a':z,'b':'1'})
    difference = divided_difference(form,'a',{'c':1})
    inner,pf = dilation.emit(form,'ab',cert['descent'])
    prop = (f'∀ a b c : ℤ, ({expr(poly)} = 0 ∨ {s} ∣ ({base})) → '
            f'Adynatos.Integrality.Bound (fun a b => {expr(form)}) {e} {s} {z}')
    lines = [f'have descent : {inner} := by','  '+pf.replace('\n','\n  '),
             'intro a b c given',
             f'have div : {s} ∣ ({base}) := by',
             '  rcases given with eq|dvd', '  case inr => exact dvd',
             f'  refine ⟨-({expr(cert["quotient"])}),?_⟩',
             '  linear_combination eq',
             f'refine Adynatos.Integrality.project (fun a b => {expr(form)}) {e}',
             f'  (by intros; ring) ?_ ?_ (z:={z}) div',
             '· intro a c b',f'  exact ⟨{expr(difference)}, by ring⟩',
             '· intro u v h', '  exact (descent u v (by linear_combination h)).2']
    return prop,'\n'.join(lines)
