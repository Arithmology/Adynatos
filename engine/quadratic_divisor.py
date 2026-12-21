"""Use a shifted factor of a polynomial as the modulus of a square."""
from itertools import product
from math import prod

import dilation
import exhaustive
import jump


def negative_symbol(a, n):
    """Propose a negative Jacobi symbol. Lean evaluates it independently."""
    if n<=0 or n%2==0:
        return False
    sign = 1
    while n>1:
        a %= n
        if not a:
            return False
        while a%2==0:
            if n%8 in (3,5):
                sign = -sign
            a //= 2
        if a%4==n%4==3:
            sign = -sign
        a,n = n,a
    return sign<0


def value(poly, row):
    return sum(c*prod(row[v] for v in term) for term,c in poly.items())


def search(poly, vs):
    """At x=r look for a*y²+c. Each factor of P-P(r) divides (a*y)²+a*c."""
    solutions = {}
    for x in vs:
        for r in (0,1,-1,2,-2):
            f = {'':r} if r else {}
            rest = jump.substitute(poly,{x:f})
            y = exhaustive.variables(rest)
            if len(y)!=1 or set(rest)!={y+y,''}:
                continue
            a,c = rest[y+y],rest['']
            rad = -a*c
            b = rad//4 if rad%4==0 else rad
            period = 4*abs(b)
            if period>16:
                continue
            line = jump.add({x:1},f,-1)
            q = exhaustive.divided_difference(poly,x,f)
            if a>0:
                q = jump.add({},q,-1)
            # q*(x-r) = |a|*y² + sign(a)*c. For a negative radicand,
            # positivity of q also fixes the sign of the linear factor.
            form = exhaustive.complete_squares(q,exhaustive.variables(q))
            if b<0 and (not form or form['multiplier']<0 or form['n']>=0):
                continue
            for m in range(period,17,period):
                if m**len(vs)>512:
                    break
                if m not in solutions:
                    rows = (dict(zip(vs,row)) for row in product(range(m),repeat=len(vs)))
                    solutions[m] = [row for row in rows if value(poly,row)%m==0]
                for d,e in [(q,line),(line,q)]:
                    rs = sorted({value(d,row)%m for row in solutions[m]})
                    classes = {v%period for v in rs}
                    if b>0:
                        classes.update((-v)%period for v in rs)
                    if rs and all(negative_symbol(b,v) for v in classes):
                        return dict(a=a,rad=rad,b=b,y=y,q=q,d=d,e=e,m=m,rs=rs,
                                    classes=sorted(classes))


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        vs = ''.join(binders.values())
        if 2<=len(vs)<=4 and len(poly)<=24 and (plan:=search(poly,vs)):
            return dict(method='quadratic_divisor',poly=poly,variables=vs,
                        args=list(binders),plan=plan)


def restriction(poly, variables, d, name, m, rs):
    return [f'have mem : {name} % {m} ∈ {rs} := Adynatos.QuadraticDivisor.restrict {m}',
            f'  {dilation.expression(poly,variables)} {dilation.expression(d,variables)}',
            f'  {rs} [{",".join(variables)}] (by decide)',
            '  (by simp only [List.length_cons,List.length_nil]; decide +kernel) eq',
            'simp only [List.mem_cons,List.not_mem_nil,or_false] at mem']


def emit(poly, variables, plan):
    p = plan
    a,b,y = p['a'],p['b'],p['y']
    m,rs = p['m'],p['rs']
    q,d,e = map(jump.expr,(p['q'],p['d'],p['e']))
    prop = f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'
    lines = [f'intro {" ".join(variables)} eq',
             f'let divisor : ℤ := {d}',
             *restriction(poly,variables,p['d'],'divisor',m,rs),
             f'have div : divisor ∣ ({a}*{y})^2-({p["rad"]}) := by',
             f'  refine ⟨{abs(a)}*({e}), ?_⟩',
             f'  dsimp [divisor]; linear_combination ({a})*eq']
    if b<0:
        form = exhaustive.complete_squares(p['q'],exhaustive.variables(p['q']))
        squares = ', '.join(f'sq_nonneg ({j}*{v}+({k}))' for v,(_,j,k) in form['parts'].items())
        lines += [f'have pos : 0 < ({q} : ℤ) := by nlinarith only [{squares}]']
        if p['q']!=p['d']:
            lines += ['have hd : 0 < divisor := by','  by_contra! h',
                      '  have le := mul_nonpos_of_nonpos_of_nonneg h pos.le',
                      '  dsimp [divisor] at le',f'  nlinarith only [eq, le, sq_nonneg {y}]']
        else:
            lines += ['have hd : 0 < divisor := pos']
    cases = ' ∨ '.join(f'divisor.natAbs % {4*abs(b)} = {v}' for v in p['classes'])
    lines += [f'apply Adynatos.QuadraticDivisor.reject (b:=({b})) div (by omega) (by decide)',
              f'have cover : {cases} := by omega']
    if len(p['classes'])==1:
        lines.append('norm_num [cover]')
    else:
        lines.append('rcases cover with '+'|'.join('hit' for _ in p['classes'])+
                     ' <;> norm_num [hit]')
    return prop, '\n'.join(lines)
