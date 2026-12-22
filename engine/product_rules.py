"""Eliminate unordered triples of signed factors by their sum and product."""
from math import isqrt, lcm
import jump
from refutation import counts, discover as refute, render


def radius(n):
    """Integer floor cube root for a nonnegative argument."""
    lo,hi = 0,1
    while hi**3<=n:
        hi *= 2
    while hi>lo+1:
        mid = (hi+lo)//2
        if mid**3<=n:
            lo = mid
        else:
            hi = mid
    return lo


def attempt(scale,total,rhs,params,budget=100000):
    if type(scale) is not int or scale==0:
        raise ValueError('expected a nonzero integer scale')
    params = tuple(params)
    D = radius(max((abs(rhs(t)) for t in params),default=0)//abs(scale))

    def choices(ctx,i):
        if i==0:
            return params
        if 0 not in ctx:
            return None
        r = rhs(ctx[0])
        return (a for a in range(-D,D+1) if r==0 or (a and r%(scale*a)==0))

    def reject(ctx):
        if 0 not in ctx or 1 not in ctx:
            return None
        t,a = ctx[0],ctx[1]
        z = (scale*a*(total(t)-a))**2-4*scale*a*rhs(t)
        if z<0:
            return 0
        n = isqrt(z)
        return n if n*n<z else None

    return D,refute([0,1],choices,reject,budget=budget)


def discover(trees):
    """Recognize a fixed sum and product on exactly the same three binders."""
    sums,products = {},{}
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)!=3:
            continue
        key = tuple(sorted(binders))
        constant = -poly.pop('',0)
        if poly=={'a':1,'b':1,'c':1}:
            sums[key] = constant
        elif poly=={'abc':1}:
            products[key] = constant
    for args,s in sums.items():
        p = products.get(args)
        # Bound certificate construction, never the quantified integers.
        if not p or abs(p)>=1025**3:
            continue
        d,r = attempt(1,lambda _:s,lambda _:p,[0])
        if r.tree is not None:
            splits,leaves = counts(r.tree)
            plan = dict(total=s,product=p,D=d,splits=splits,leaves=leaves)
            return dict(method='product_rules',poly={'abc':1,'':-p},variables='abc',
                        args=list(args),plan=plan)


def emit(poly,variables,plan):
    s,p = plan['total'],plan['product']
    d,r = attempt(1,lambda _:s,lambda _:p,[0])
    if variables!='abc' or poly!={'abc':1,'':-p} or d!=plan['D'] or r.tree is None:
        raise ValueError('inconsistent refutation')
    prop = f'∀ a b c : ℤ, a+b+c=({s}) → a*b*c=({p}) → False'
    proof = (f'exact Adynatos.Refutation.Product.fixed (s:=({s})) (p:=({p})) '
             f'(D:={d}) (by decide +kernel) {render(r.tree)} (by decide +kernel)')
    return prop,proof


def project(scale,total,rhs,modulus,budget=100000):
    """Exclude entire parameter classes. Lean also requires congruence preservation."""
    from refutation import project as partition
    if type(modulus) is not int or modulus<2:
        raise ValueError('expected a modulus of at least two')
    def at(t):
        def reject(ctx):
            if 1 in ctx and 2 in ctx:
                a,b = ctx[1],ctx[2]
                if (scale*a*b*(total(t)-a-b)-rhs(t))%modulus:
                    return 0
        return refute([1,2],lambda ctx,k:range(modulus),reject,budget=budget)
    return partition(0,range(modulus),at)


def projections(scale,total,rhs,moduli,budget=100000):
    """Keep strictly stronger filters. A complete obstruction stands alone."""
    guards = []
    period = 1
    for m in moduli:
        keep,tree = project(scale,total,rhs,m,budget)
        if not keep:
            return [(m,keep,tree)]
        if len(keep)==m:
            continue
        joint = lcm(period,m)
        if any(t%m not in keep and all(t%n in allowed for n,allowed,_ in guards)
               for t in range(joint)):
            guards.append((m,keep,tree))
            period = joint
    return guards
