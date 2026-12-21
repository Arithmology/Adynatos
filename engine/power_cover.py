"""Cover both signs by proved power-gap tails plus checked finite prefixes."""
import family_cover
import jump
import power_gap


def arm(f,x,y,a,n,sign,limit):
    signed = {t:c*sign**len(t) for t,c in f.items()}
    poly = jump.add(signed,{y*n:-a})
    hit = power_gap.tail(poly,x,limit)
    if not hit:
        return
    h,shifted,cert = hit
    if cert['y']!=y:
        return
    rays = [[0,1,h]]
    cover = family_cover.periodic(rays)
    cuts = []
    for i in range(cover['start']):
        v = sum(c*i**len(t) for t,c in signed.items())
        if v<0 and n%2==0:
            cuts.append(0)
            continue
        low,high = 0,1
        while a*high**n<=abs(v):
            low,high = high,2*high
        while low+1<high:
            mid = (low+high)//2
            if a*mid**n<=abs(v):
                low = mid
            else:
                high = mid
        if a*low**n==abs(v):
            return
        cuts.append(low)
    return dict(rays=rays,period=cover['period'],cuts=cuts,poly=shifted,cert=cert)


def plan(poly,limit=63):
    for x,y in ('ab','ba'):
        terms = [t for t in poly if y in t]
        if len(terms)!=1 or terms[0]!=y*len(terms[0]):
            continue
        n = len(terms[0])
        if n<2 or max(map(len,poly))<2*n:
            continue
        c = poly[terms[0]]
        f = {t:(v if c<0 else -v) for t,v in poly.items() if y not in t}
        pos = arm(f,x,y,abs(c),n,1,limit)
        if pos and (neg:=arm(f,x,y,abs(c),n,-1,limit)):
            return dict(x=x,y=y,a=abs(c),n=n,f=f,arms=[pos,neg])


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)==2 and (p:=plan(poly)):
            return dict(method='power_cover',poly=poly,variables='ab',args=list(binders),plan=p)


def emit(poly,variables,cert):
    if variables!='ab' or not cert or cert!=plan(poly):
        raise ValueError('incomplete power cover')
    ns = 'Adynatos.FamilyCover'
    x,y,a,n = (cert[k] for k in ('x','y','a','n'))
    f = power_gap.expr(cert['f'])
    prop = f'∀ a b : ℤ, {a}*{y}^{n}={f} → False'
    proof = ['intro a b eq',f'apply {ns}.signed (fun {x} : ℤ => {f}) eq']
    for row in cert['arms']:
        rs = family_cover.rays(row['rays'])
        goal,script = power_gap.emit(row['poly'],variables,row['cert'])
        args = ' '.join('w' if v==y else '(j:ℤ)' for v in variables)
        proof.extend([
            f"· refine {ns}.arm {rs} {row['period']} {row['cuts']} (by decide) (by decide) "
            "(by decide +kernel) (by decide +kernel) ?_",
            '  intro r hr j w e',
            '  simp only [List.mem_singleton] at hr',
            '  subst r',
            f'  simp only [{ns}.val,zero_mul,zero_add,one_mul,Nat.cast_add] at e',
            f'  have gap : {goal} := by\n    '+script.replace('\n','\n    '),
            f'  apply gap {args} <;> first | positivity | rw [e]; ring'])
    return prop,'\n'.join(proof)
