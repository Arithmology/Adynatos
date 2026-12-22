# Exact division and the square test

For integer polynomials $d,s,r$, an integer $v$ satisfying $d v(v+s)=r$ exists exactly when there are integers $Q,w$ with

$$dQ=r,\qquad w^2=s^2+4Q.$$

Both tests must use the **same** quotient. The reverse implication uses the parity of $w$ and $s$. At $d=0$ the equation only requires $r=0$. [Coupled.lean](../../lean/Coupled.lean) checks both directions without dividing by zero.

## Automatic search

[The detector](../../engine/coupled.py) tries both variable orders on expanded bivariate equations. It recovers the shift by polynomial division. On each infinite tail it tries to place either a scaled quotient or a scaled discriminant strictly between consecutive integers or squares. It checks every intervening parameter separately. Missing coverage, an integral root or a search limit leaves this method without a proof.

On the [ten development inputs](cases.json) at depth three, disabling only this detector proves three claims. Enabling it proves six. One gain is a translation of another input. The other two are

* $4(t^2+1)v(v+1)=t^3+8t-1$.
* $4(t^2+1)v(v+t)=(t^2+1)(t^4+14t^2+1)$.

[Both pass every fixed positive modulus](Controls.lean). In the first example, $t=0$ gives a rational discriminant of zero with quotient $-1/4$. At $t=1$ the quotient is one and the discriminant is five. The proof covers all integers. The four represented controls stay open, including a zero divisor. These are development checks, not a population success rate.

## Moving divisors

For an affine $S$ and cubic $R$, the second entry point finds a step $a$ and a polynomial square centre after substituting $h=t+a u n^2$ in $d=qu$, $s=S(h)+u$, $r=R(h)$. It divides only $R(h)-R(t)$ by $qu$, leaving the exact condition $quz=R(t)$. The [fixed-offset rule](../../engine/fixed_offset.py) can exhaust every positive divisor when $R(t)$ is a nonzero multiple of $q$. Each surviving divisor needs a proof for all $n$. The finite search budgets only limit discovery. Lean checks the divisor list, the finite part of each square test and the entire tail.

The engine contains no target list. The pilot supplies the signed branch comparison and interval estimates. The local certificate search in [cubic_lift.py](../../engine/cubic_lift.py) uses a [finite-field image bound](../../lean/CubicImage.lean), lifting and the Chinese remainder theorem. It certifies limitations on congruence arguments only.

## Seven signed cube equations

For each $k$ in [targets.json](../../targets.json), the [source proof](trial.py) starts from $x^3+y^3+z^3=k$. With $h=|x+y+z|$, each solution forces a signed branch $K=k$ or $-k$, a positive smaller factor $u$ and

$$3uQ=h^3-K,\qquad w^2=(2h+u)^2+4Q.$$

The ordering inequalities are retained in [Remaining](Windows.lean). Three results hold on both signs for all seven inputs.

1. With $h=3un^2+t$, the discovered centre is $A=6un^3+3(t+u)n$. The square would equal $A^2+3(t+u)^2n^2+(2t+u)^2+4z$ with $3uz=t^3-K$. For $n>0$, $t\ge0$, $(t+u)^2\le un$ and $|K|\le un^2$ this lies strictly between $A^2$ and $(A+1)^2$.
2. Independently, $|h-3un^2|\ge6$ for **every** integer $n$. Divisibility by three leaves only offsets $-3,0,3$ at smaller distances. [Offset certificates](offsets.py) exclude all 202 divisor cases across the fourteen signed branches, including 3,812 finite entries and proofs on the remaining tails.
3. For any finite list of positive moduli, [survivors](Survivors.lean) exist with $h,u$ arbitrarily large, **exact** division, the ordering inequalities, and the same quotient passing all the square and product congruences. There are examples inside the first exclusion. There are also examples outside it at distance greater than $u$ from every $3un^2$. The examples may depend on the list. This rules out closing the gap by combining these cuts with any fixed finite list of congruences of the indicated form.

The gap is the exact square equality on the remaining unbounded region. No original equation is refuted. The local certificates establish neither the existence of integer solutions nor independence from any axiomatic system.

## Replay

From the repository root after [installation](../../README.md#install), use a fresh directory.

~~~sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases research/coupled/cases.json --out "$run/controls"
lake env python3 -BS research/coupled/trial.py --out "$run/branches"
lake env python3 -BS research/coupled/offsets.py --out "$run/offsets"
python3 -BS research/coupled/residual.py > "$run/residual.json"
lake env python3 -BS theorems.py --cases "$run/residual.json" --out "$run/residual"
for f in controls branches offsets residual; do
  lake env python3 -BS recheck.py "$run/$f" || exit 1
done
~~~

The branch export contains seven necessary implications, fourteen interval exclusions, seven two-sign limitations and two local controls. Its obligations are still open. The offset export contains fourteen independent implications. The last search includes the new cuts, the two impossible controls and a represented neighbor. Only named proof roots are certified.
