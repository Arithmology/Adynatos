"""Present both remaining branches to theorem search without extra imports."""
import json
from trial import HERE, ROOT, source


def cases():
    controls = json.loads((HERE/'cases.json').read_text())
    rows = {name:controls[name] for name in ('variable','quartic','neighbor')}
    for k in json.loads((ROOT/'targets.json').read_text()):
        bound = source(k)[3]['bound']
        for sign,j in [('pos',k),('neg',-k)]:
            rows[f'{sign}{k}'] = (
                f'∀ h u Q w : ℤ, {bound}<h → 0<u → 32*u<12*h → 3*u*Q=h^3-({j}) → '
                'u*(2*h+2*u)≤Q → w^2=(2*h+u)^2+4*Q → 2*h+3*u≤w → '
                '11*h<16*(w-(2*h+u)) → (∀ n : ℤ, 6≤|h-3*u*n^2|) → '
                f'(¬ ∃ n t : ℤ, 0<n ∧ 0≤t ∧ h=3*u*n^2+t ∧ (t+u)^2≤u*n ∧ {k}≤u*n^2) → False')
    return rows


if __name__=='__main__':
    print(json.dumps(cases(),ensure_ascii=False,indent=2))
