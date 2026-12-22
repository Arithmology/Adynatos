# Can Adynatos refute locally soluble cubic equations?

The [24 inputs](cases.json) were fixed before testing the engine at [e95620d](https://github.com/Arithmology/Adynatos/commit/e95620d509e30c35efcf2a3839ad6b28141824f7). Each claim concerns unrestricted signed integers, with nonzero hypotheses shown explicitly. A success requires a proof of the original claim checked by Lean and Nanoda. Only the original statements go to theorem search. The literature, local proofs and known witnesses are kept separate.

## Results

At depth three, Adynatos refuted **13 of 17 target claims**. All seven represented controls returned UNKNOWN. The [baseline](https://github.com/Arithmology/Adynatos/tree/a30b1a8/research/known_cubics) proved eight at depths three and six. Five of its nine misses now have certificates. See [the published proofs and what transfers](arguments.md).

| Group | Proved | Route used by the final proof |
|---|---:|---|
| Weighted affine cubics passing every modulus | 3 / 7 | A prime divisor of a quadratic norm would have incompatible cubic residue properties |
| Selmer and Fermat | 2 / 2 | Integral lift and descent for Selmer, transport to a checked power theorem for Fermat |
| Prime and prime-square twists | 3 / 3 | Built-in cube descent |
| Three modular comparisons | 3 / 3 | Direct exclusion modulo 9 |
| Mixed products | 2 / 2 | Growth reduction |
| Represented controls | 0 / 7 | All returned UNKNOWN as expected |

The three equal-coefficient equations and two mixed products pass every modulus. The first three now close by descent on a norm and the mixed products close by a growth inequality. The three prime-parameter equations and Cassels–Guy remain UNKNOWN. The [source audit](arguments.md#three-equations-with-a-prime-parameter) identifies a problem in the reference argument for the prime-parameter family. These three targets need independent confirmation. This is a result for a selected set and a fixed search budget. UNKNOWN is inconclusive.

## The seven closest comparisons

These weighted equations change the coefficients in the sum of three cubes. In each case every finite collection of congruences has a common triple. This by itself says nothing about a single integer triple satisfying the equation. They form three groups, so seven instances should not be read as seven independent methods.

| Inputs | Equation | Reference and scope |
|---|---|---|
| equalA–C | $a(x^3+y^3)-2bz^3=b$ | [Lyczak, Mitankin and Uppal, §6, (6.1)](https://arxiv.org/pdf/2311.10008#page=22) with $(a,b)=(17,11),(17,29),(53,11)$. Each pair is coprime, congruent to $(17,11)$ modulo 18 and has all prime factors congruent to 5 modulo 6. |
| primeA–C | $125x^3+5qy^3+4qz^3=2$ | [Proposition 8.11](https://arxiv.org/pdf/2311.10008v4#page=34) claims impossibility for $q=17,53,71$. The projective obstruction it invokes fails as stated at 71. |
| casselsGuy | $5x^3+9y^3+10z^3=12$ | An integer triple would give the rational projective point $[x:y:z:-1]$ on the [Cassels–Guy surface](https://arxiv.org/pdf/1409.8423#page=1). |

The first two groups have rational points. In the last group the projective surface has no rational point. Projective local solubility by itself would not certify local **integral** solubility on that chart.

[LocalCubes.lean](LocalCubes.lean) checks local solubility independently. At a prime avoiding $3abck$ for the equation $ax^3+by^3+cz^3=k$, each weighted cube set has at least $(p+2)/3$ elements. Cauchy–Davenport gives every residue as a sum of the three sets. Scaling the resulting triple gives a simple root for lifting. At exceptional primes, [validate.py](validate.py) finds a line with a simple root after removing fixed content. The proof verifies that the exceptional primes cover every prime divisor of $3abck$, lifts to all powers and uses the Chinese remainder theorem. The final statement uses one triple for the entire supplied list. The triple may change with the list.

## Other comparisons

* **Homogeneous cubics.** [Selmer's example](https://kconrad.math.uconn.edu/blurbs/gradnumthy/selmerexample.pdf) rules out a nontrivial zero of $3x^3+4y^3+5z^3$. The input asks for the consequence with $z\ne0$. [Fermat's theorem at exponent three](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/Three.html) excludes nonzero $x,y,z$ with $x^3+y^3=z^3$ after moving negative cubes across the equality. Three further inputs use $x^3+y^3=kz^3$, $z\ne0$, for $k=29,41,23^2$. The engine already has a [descent rule](../../lean/CubeDescent.lean) covering certain primes and prime squares.
* **Modular checks.** The unweighted totals 112 and 392 are 4 and 5 modulo 9. Three cubes from $0,\pm1$ cannot reach these residues. The weighted coefficients 5, 9 and 10 cannot attain 2 modulo 9 either.
* **Mixed products.** For $axyz=b(x+y+z)+c$ with $(a,b,c)=(11,2,1)$ or $(13,3,2)$, no variable can vanish because $b$ does not divide $c$. Otherwise each absolute value is at most $|xyz|$, contradicting $a>3b+c$. Every modulus works locally. On prime powers coprime to $b$ set $x=y=0$ and solve for $z$. On the remaining ones take $x=y=1$ and invert $a-b$. Combine the triples by the Chinese remainder theorem.
* **Represented controls.** Seven false impossibility claims include nearby changes of right side, a sum of two cubes with $k=35$ and a missing nonzero condition. The independent checker proves the negation of each frozen claim using a supplied witness.

## Replay

From the repository root after [installation](../../README.md#install), use a fresh output directory. The independent validation also needs mathlib's Cauchy–Davenport module.

~~~sh
out=$(mktemp -d)
lake env python3 -BS theorems.py --depth 3 --cases research/known_cubics/cases.json --out "$out/benchmark"
lake env python3 -BS recheck.py "$out/benchmark"
lake env python3 -BS theorems.py --depth 6 --cases research/known_cubics/cases.json --out "$out/deeper"
lake env python3 -BS recheck.py "$out/deeper"
lake build Mathlib.Combinatorics.Additive.CauchyDavenport
lake env python3 -BS research/known_cubics/validate.py --out "$out/validation"
lake env python3 -BS recheck.py "$out/validation"
~~~

The search audit records the route and proof root for each success. The validation audit has seven congruence statements, seven negated claims, six rational witnesses with denominators cleared and one projective check at 71. None of the validation roots counts toward the search score.
