# A reduced difference quotient in three signed cubes

For signed integers $x^3+y^3+z^3=k$ with $|k|\le1000$ and $k\equiv\pm3\pmod9$,
let $a/b=|x-y|/|z|$ in lowest terms, $a\ge0$, $b>0$. Then

$$a<69b^4,\qquad a^2<4761b^8<4761b^{11}\quad (b>1).$$

At $b=1$ the two upper bounds coincide and the strict inequality still holds.
[SevenBound.lean](SevenBound.lean) proves all three conclusions with the cross
product $a|z|=b|x-y|$. The residue hypothesis forces $z\ne0$. All orderings and
both signs of $k$ are covered. This is a necessary condition. It leaves the
existence of unrestricted integer representations undecided.

## How the proof works

1. Set $z=bw$ and $s=-(x+y)$. The residues of the three bases modulo 3 are
   equal and nonzero. Thus $s\ne0$, $3\mid a$ and $3\nmid bw$. The exact identity
   $s^3+3a^2sw^2-4b^3w^3=-4k$ supplies a uniform bound of 4000.
2. Suppose $a\ge69b^4$. Choose $u\ge v>0$ with $uv=a^2$ and
   $u^3-v^3=4b^3$. Then $r=u-v$ satisfies $r^3+3a^2r=4b^3$.
   Factoring the difference of the two cubics gives
   $|a^2s-a^2rw|\le1334/|w|^2$. The nonzero integer $3a^2s-4b^3w$
   rules out $|w|<16200a^3$.
3. For each odd $n$, form a homogeneous polynomial $F$ of degree $n$.
   [SevenWeights](SevenWeights.lean) proves its coefficients are integers,
   their sum is at most $32^n$, and the endpoint coefficient is a unit modulo 3.
   [SevenInterp](SevenInterp.lean) proves a divided-difference estimate by
   inserting the largest missing exponent. [SevenNodes](SevenNodes.lean)
   applies it to the exponents $3i,3i+1$ for $0\le i\le n$. This gives the
   error for every order before summing over the height intervals.
4. Write $X=u^3$, $Y=v^3$. [SevenIntegral](SevenIntegral.lean) proves that

   $$\frac{(a^2s-Xw)F(Y,X)+(a^2s+Yw)F(X,Y)}{X+Y}$$

   is an integer nonzero modulo 3. It uses the two roots $X,-Y$ of
   $T^2-4b^3 T-a^6$ and evaluates their reductions at $4b^3,0$.
5. [SevenEstimate](SevenEstimate.lean) bounds the two contributions to its
   absolute value. At order $n=2j+3$ use the full height interval
   $450(36a^3)^{j+1}\le |w|<450(36a^3)^{j+2}$, $j\ge 0$. The lower endpoint
   gives a first contribution strictly below one half. Multiplying the
   normalized remainder bound by the upper endpoint gives

   $$E_j=450(36a^3)^{j+2}\frac{2\cdot32^{2j+3}b^{12j+21}}{a^{6j+12}}.$$

   [SevenSeries](SevenSeries.lean) proves $E_0\le 3/8$ and
   $E_{j+1}/E_j=36\cdot32^2b^{12}/a^3\le 1/8$ via the geometric closed form.
   Thus the infinite series converges and $\sum_{j=0}^\infty E_j\le 3/7$.
   [SevenCover](SevenCover.lean) finds the interval containing each remaining
   height and bounds its second contribution by this sum. The two
   contributions total strictly less than one, contradicting step 4.

This proof replaces the earlier Gauss continued fraction and lcm estimates
with interpolation at every order and a convergent geometric majorant.
The coefficient arithmetic uses the 3-part of a factorial and elementary
product bounds. The proof is independent of the separate fixed-form Thue
computations.

## Verification

Use the repository's pinned Lean and mathlib environment with leanexport and
nanoda_bin available. From the repository root, choose a fresh output directory.

```sh
lake env python3 -BS research/quotient_bound/verify.py /tmp/seven-proof
lake env python3 -BS recheck.py /tmp/seven-proof
```

The first command checks the source, audits all four theorem roots, exports
their dependencies and runs Nanoda. The second verifies the manifest and
replays the archived export. The verified roots are Seven.series_bound, Seven.numerator,
Seven.strong and Seven.original. The only permitted axioms are propext,
Classical.choice and Quot.sound. There is no solver call or numerical search
in the proof. [verify.py](verify.py) leaves the parent problem open.
