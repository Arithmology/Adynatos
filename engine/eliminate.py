"""Search for consequences with a polynomial identity tracking every premise."""
from math import gcd

import frames
import integrality
import jump
import quotient
import reductions
from power_gap import expr


def variables(ps):
    return ''.join(sorted(set(''.join(t for p in ps for t in p))))


def cancel(x,y,pivot):
    a,b = x[0][pivot],y[0][pivot]
    d = gcd(a,b)
    out = [jump.add(frames.scale(f,b//d),g,-a//d) for f,g in zip(x,y)]
    h = gcd(*(c for p in out for c in p.values()))
    if h>1:
        out = [{t:c//h for t,c in p.items()} for p in out]
    return out


def consequences(ps):
    """Eliminate monomials from F_i and x_j F_i without dividing by x_j."""
    vs = variables(ps)
    if not 2<=len(ps)<=6 or len(vs)>5 or any(not p or len(p)>30 or max(map(len,p))>7 for p in ps):
        return
    seen = set()
    for axis in vs:
        pivots = {}
        for monomial in ('',*vs):
            for i,p in enumerate(ps):
                row = [jump.multiply(p,{monomial:1})]+[{} for _ in ps]
                row[i+1] = {monomial:1}
                while row[0]:
                    top = max(row[0],key=lambda t:(t.count(axis),len(t),t))
                    if top not in pivots:
                        pivots[top] = row
                        break
                    row = cancel(row,pivots[top],top)
                    if any(abs(c).bit_length()>192 for f in row for c in f.values()):
                        break
                    if not row[0] or sum(bool(f) for f in row[1:])<2:
                        continue
                    if axis in variables(row[:1]):
                        continue
                    k = gcd(*row[0].values())
                    reduced = {t:c//k for t,c in row[0].items()}
                    key = tuple(sorted(reduced.items()))
                    if key not in seen:
                        seen.add(key)
                        yield dict(poly=reduced,scale=k,multipliers=row[1:])


def downstream(poly):
    vs = variables([poly])
    if not vs:
        return dict(kind='constant')
    if len(vs) not in (2,3):
        return
    names = dict(zip(vs,'abc'))
    local = {''.join(names[v] for v in t):c for t,c in poly.items()}
    if len(vs)==2:
        if cert:=quotient.norm(local) or quotient.cycle(local):
            return dict(kind='quotient',local=local,cert=cert)
        if cert:=integrality.plan(local):
            return dict(kind='integrality',local=local,cert=cert)
    elif (cert:=reductions.plan(local)) and cert['closed']:
        return dict(kind='reductions',local=local,cert=cert)


def plan(ps):
    for relation in consequences(ps):
        if rule:=downstream(relation['poly']):
            return dict(**relation,rule=rule)


def discover(trees):
    if not 2<=len(trees)<=6:
        return
    binders = {}
    try:
        ps = [jump.read_tree(t,binders) for t in trees]
    except ValueError:
        return
    if binders and (cert:=plan(ps)):
        return dict(method='eliminate',poly=ps,variables=''.join(binders.values()),
                    args=list(binders),plan=cert)


def emit(ps,vs,cert):
    if not cert or cert!=plan(ps) or not vs or not set(variables(ps))<=set(vs)<=set('abcde'):
        raise ValueError('inconsistent polynomial elimination')
    tags = [f'h{i}' for i in range(len(ps))]
    prop = f'∀ {" ".join(vs)} : ℤ, '+''.join(f'{expr(p)} = 0 → ' for p in ps)+'False'
    combination = ' + '.join(f'({expr(m)}) * {tag}' for m,tag in zip(cert['multipliers'],tags) if m)
    p = cert['poly']
    proof = [f'intro {" ".join(vs)} {" ".join(tags)}',
             f'have step : ({cert["scale"]}:ℤ) * ({expr(p)}) = 0 := by',
             '  linear_combination '+combination,
             'have reduced := (mul_eq_zero.mp step).resolve_left (by decide)']
    rule = cert['rule']
    if rule['kind']=='constant':
        proof += ['norm_num at reduced']
    else:
        module = dict(quotient=quotient,integrality=integrality,reductions=reductions)[rule['kind']]
        args = variables([p])
        inner,term = module.emit(rule['local'],'abc'[:len(args)],rule['cert'])
        proof += [f'have finish : {inner} := by','  '+term.replace('\n','\n  ')]
        sign = '-' if rule['kind']=='quotient' and p['']<0 else ''
        proof += [f'apply finish {" ".join(args)}',f'linear_combination {sign}reduced']
    return prop,'\n'.join(proof)
