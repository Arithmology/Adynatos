# Discovering reductions from coefficients

Adynatos now searches for a polynomial consequence that it can refute. Each proposed reduction has to hold for **every** integer tuple satisfying the input equations. A necessary condition can be useful even when there is no way to recover the original tuple from it. Only a contradiction disposes of the original claim.

## Replay

From the repository root after [installation](../../README.md#install), run

~~~sh
run=$(mktemp -d)
python3 -BS research/reductions/cases.py > "$run/batch.json"
lake env python3 -BS reduce_claims.py --cases "$run/batch.json" --out "$run/proof"
lake env python3 -BS recheck.py "$run/proof"

python3 -BS research/reductions/cases.py --from-proof "$run/proof" > "$run/raw.json"
lake env python3 -BS theorems.py --cases "$run/raw.json" --out "$run/fresh"
lake env python3 -BS recheck.py "$run/fresh"

lake env python3 -BS research/reductions/limits.py --out "$run/limits"
lake env python3 -BS recheck.py "$run/limits"
~~~

The [typed input](cases.py) is a JSON object mapping identifiers to one through six polynomials, each equated to zero. A polynomial is a map from sorted monomials to nonzero signed integer coefficients of magnitude below $2^{63}$. Use the empty string for a constant. The reader accepts up to 30 terms of degree at most seven in $a,b,c,d,e$. For example, `{"p":[{"abc":5,"a":-2,"b":-2,"c":-2,"":-3}]}` states $5abc=2(a+b+c)+3$.

* `Checked.exclude_*` proves impossibility over the original variables.
* `Checked.reduce_*` proves a necessary condition. When it exports branches, it also proves that refuting all of them suffices. An empty branch map on an open claim means no follow-up was generated.
* `Checked.local_*` certifies that fixed congruences alone cannot refute the equation. It can coexist with an exclusion.
* `obligations.json` lists the unresolved cases. A batch with no certifiable propositions returns `NO_CLAIMS` and creates no proof directory.

The [standard search](../../theorems.py) tries complete reductions automatically. Its optional `reductions.json` records proposals only. Use [reduce_claims.py](../../reduce_claims.py) for checked partial results. The native Lean input remains a trusted source interface.

## What the engine discovers

1. [Elimination](../../engine/eliminate.py) cancels monomials in the equations and their products with individual variables. It keeps a polynomial multiplier for each premise. A checked identity $cG=\sum_i A_i F_i$ with $c\ne0$ transfers the search to $G=0$. No variable has to be nonzero. Intermediate coefficients have a 192-bit search budget.
2. For ternary cubics in $a,b,c$, [the search](../../engine/frames.py) looks for planes on which the polynomial depends on just one linear form. A transverse derivative gives linear or quadratic equations for the plane offset. Three independent planes can expose affine factors $A,B,C$ with $A+B+C=S(T)$ and $qABC=R(T)$. Lean checks the identity globally, including where a factor vanishes.
3. [The next step](../../engine/reductions.py) tries fixed congruences or a finite interval with two unbounded sides. A [growth bound](../../lean/FrameBounds.lean) rules out small nonzero products. For $S>0$ and $27R>qS^3$, two factors must be negative. Ordering their magnitudes gives an exact product and a square identity. [Rational bounds](../../lean/FactorBand.lean) constrain the two factors separately.

The default direction coefficients have absolute value at most two. A plane needs a unit pivot. Undetermined offsets fall back to $[-2,2]$. Central radii run through 64, fixed moduli through 9 and the rational comparisons use denominator 32. These bounds limit discovery. A checked conclusion covers the full domain stated in its theorem.

## Controls

The first run produces 21 checked results across 19 inputs. Seven are exclusions, eleven are reductions and three are local admissibility theorems. Several controls are transformations of the same example.

| Input | Result |
|---|---|
| $5abc=2(a+b+c)+3$ | Refuted for all integers. Every finite list of positive moduli admits an arbitrarily large common triple. |
| The same equation after substituting $(a+b+1,b+c-2,c+2)$ | Both results recovered from expanded coefficients. |
| $5abc=2d+3$, $d=a+b+c$ | Eliminate $d$ and refute by growth. |
| $ac+1=34b^2$, $c=a$ | Eliminate a variable and refute the resulting negative Pell equation. |
| $(a^2+2)c+ab=(a^2+1)^2+a^3$, $b=a^2$ | Cancel $ab$ and use integrality. The resulting numerator has remainder one modulo $a^2+2$. |
| Cube totals 4 and 5 | Both excluded. |
| Cube totals 3 and 6, the growth equation with $-1$ replacing $+3$, the norm equation with 2 replacing 34 | Represented controls remain open. |
| Total 114 after substituting $(a+b+1,b+c-2,c+10000)$ | The same two restrictions are recovered. |

The growth example was selected during development after screening moduli 2 through 80. The separate [affine section proof](../../lean/LinearPatches.lean) uses two coprime slopes to cover every finite list. For the global proof write $s=a+b+c$. Outside $|s|\le4$, the nonzero product would have to satisfy $5(|s|-2)\le |2s+3|$, which is impossible. The finite proof covers the remaining nine sums, with no bound on individual coordinates.

## Three cubes

The input gives only the coefficients of $x^3+y^3+z^3-k$. The search finds $T=x+y+z$, the three pair sums, their sum $2T$ and their product $(T^3-k)/3$. It excludes a central interval before separating the signs.

| $k$ | 114 | 390 | 627 | 633 | 732 | 921 | 975 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Automatically excluded $|T|\le B$ | 13 | 20 | 23 | 23 | 24 | 26 | 27 |

The earlier [explicit reduction](../refutation/README.md#three-cubes) already excluded $|T|\le48$. The advance is automatic discovery and the two unbounded cases. Write $H=|T|>B$ and $\varepsilon=\operatorname{sign}(T)$. Every solution requires positive integers $u\le v$ with

$$
32u<12H,\qquad 11H<32v,\qquad 3uv(2H+u+v)=H^3-\varepsilon k.
$$

Put $r=H^3-\varepsilon k$. Each branch also retains $3u^2(2H+2u)\le r$ and $(3u(2H+u))^2+12ur=(3u(2H+u+2v))^2$. The square follows from the product. It exposes a different form for subsequent proof rules.

**A checked limit on further refutation.** Replace only the product and square equalities by congruences. For either sign and every finite list of fixed positive moduli, arbitrarily large common $H,u,v$ satisfy both congruences for every modulus and every displayed inequality exactly. The [general lemma](../../lean/BandLimit.lean) lifts $u$ first, then $H$, then $v$ within prescribed residue classes. The [application](SignedBands.lean) imports the existing modular certificates for the seven. The statement says nothing about exact solutions or tests with solution-dependent moduli.

The three-round run on the seven original equations, these fourteen exact branches and four controls produced two proofs (4 and 5). All seven original claims and all fourteen branches stayed `UNKNOWN`.

## Closing the original claim

The [composition control](composition.json) expands $13abc=13(a+b+c)^3+1$. The first stage tries moduli through 9 and leaves two sign cases. The theorem search can detect the obstruction modulo 13. This is a deliberately simple test of composition. It does not require the longer route mathematically.

~~~sh
run=$(mktemp -d)
lake env python3 -BS reduce_claims.py --cases research/reductions/composition.json \
  --out "$run/initial" --follow "$run/next"
for d in initial next/branches next/closed
do
  lake env python3 -BS recheck.py "$run/$d" || exit 1
done
~~~

The search trace records how it first found a contradiction. Branch replay runs the tactic at the successful depth and may use a shorter proof. The final export compiles the reduction again and applies the two checked theorems to the actual Lean propositions. A missing branch leaves the claim open. Substituting two copies of the same sign fails type checking. Only a complete group produces a `Checked.close_*` theorem in `next/closed`.
