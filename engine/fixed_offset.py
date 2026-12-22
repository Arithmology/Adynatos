"""Exhaust all divisors on a translated family h=t+a*u*n²."""
from math import isqrt
import coupled
import jump
from power_gap import expr
from rays import expr as series, mul, sub


def specialize(poly,u,t):
    p = jump.substitute(poly,{'t':{'':t},'u':{'':u}})
    return [p.get('n'*i,0) for i in range(1+max(map(len,p),default=0))]


def plan(q,s,r,t,limit=256):
    move = coupled.moving(q,s,r)
    if not move:
        return
    c,rem = divmod(coupled.value(r,t),q)
    if rem or not c or abs(c)>1024:
        return
    rows = {}
    for u in range(1,abs(c)+1):
        if c%u:
            continue
        p = specialize(move['p'],u,t)
        g = sub(mul(p,p),specialize(move['rem'],u,t),1,-1)
        g[0] += 4*(c//u)
        roots = []
        for n in range(limit+1):
            if end:=coupled.tail([1],[],(1,p,g),n,1):
                rows[u] = dict(roots=roots,p=end['p'])
                break
            v = coupled.value(g,n)
            b = isqrt(max(0,v))
            if b*b==v:
                return
            roots.append(b)
        else:
            return
    return dict(c=c,rows=rows,step=move['step'],quotient=move['quotient'])


def emit(q,s,r,t,cert):
    if not cert or cert!=plan(q,s,r,t):
        raise ValueError('incomplete offset proof')
    ns = coupled.NS
    c,rows,a = cert['c'],cert['rows'],cert['step']
    h = f'(({t})+{a}*u*i)'
    S = f'(fun u i : ℤ => {series(s,h)}+u)'
    R = f'(fun u i : ℤ => {series(r,h)})'
    b = jump.substitute(cert['quotient'],{'t':{'':t}})
    B = '(fun u i : ℤ => '+expr({m.replace('nn','i'):v for m,v in b.items()})+')'
    prop = f'∀ u n : ℤ, 0<u → {ns}.Joint ({q}*u) ({S} u (n^2)) ({R} u (n^2)) → False'
    lines = [f'refine {ns}.fixed {q} ({c}) {S} {R} {B} {list(rows)} '
             '(by decide) (by decide) (by decide +kernel) (by intros;ring) ?_',
             'intro u mem','simp only [List.mem_cons,List.not_mem_nil,or_false] at mem',
             'rcases mem with '+'|'.join(['rfl']*len(rows))]
    for u,row in rows.items():
        roots = row['roots']
        n = len(roots)
        p = series(row['p'],f'({n}+j)')
        F = f'(fun n : ℤ => ({S} {u} (n^2))^2+4*({B} {u} (n^2)+({c})/{u}))'
        lines += [f'· refine {ns}.forever {F} {roots} (fun j => {p}) (by decide +kernel) ?_',
                  '  intro j hj',
                  f'  rw [show (({roots} : List ℤ).length:ℤ)={n} by decide,'
                  f'show ({c}:ℤ)/{u}=({c//u}) by decide]',
                  '  refine ⟨?_,?_,?_⟩',
                  '  · ring_nf; positivity',
                  '  all_goals rw [←sub_pos]; ring_nf; positivity']
    return prop,'\n'.join(lines)
