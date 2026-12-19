"""Polynomial families of additive constraints with a prescribed product."""
from rays import mul,sub,shift,expr


def search(p):
    L,N,g,m,lo=(p[x] for x in ('offset','product','common','cofactor','min'))
    if not L or not N or not all(type(v)==int for v in L+N+[g,m,lo]) or min(g,m,lo)<1:
        raise ValueError('invalid product family')
    z=L[:]
    z[0]+=g*m
    delta=sub(N,mul(z,z),1,m*g*(m+1))
    first=shift(L,lo)
    margin=shift(delta,lo)
    if min(first)<0 or min(margin)<0 or margin[0]<=0:
        return dict(rule='open')
    return dict(rule='spread',offset=first,margin=margin)


def emit(p,cert,tag):
    L,N,g,m,lo=(p[x] for x in ('offset','product','common','cofactor','min'))
    prop=f'ProductExcluded {L} {N} {g} {m} {lo}'
    start=expr(cert['offset'],f'(t-{lo})')
    gap=expr(cert['margin'],f'(t-{lo})')
    text=f"""import FactorRule
open Adynatos
set_option maxHeartbeats 0
theorem {tag}.excluded : {prop} := by
  apply productRule (by decide)
  intro t ht
  have hx : 0≤t-{lo} := by omega
  constructor
  · rw [show evalPoly {L} t = {start} by simp only [evalPoly]; ring]
    positivity
  · apply sub_pos.mp
    rw [show evalPoly {N} t - spreadLimit (evalPoly {L} t) {g} {m} = {gap} by
      simp only [evalPoly,spreadLimit]
      ring]
    positivity
"""
    return prop,text
