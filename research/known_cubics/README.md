# Can Adynatos refute locally soluble cubic equations?

The [24 inputs](cases.json) were fixed before testing the engine at [e95620d](https://github.com/Arithmology/Adynatos/commit/e95620d509e30c35efcf2a3839ad6b28141824f7). Each claim concerns unrestricted signed integers, with nonzero hypotheses shown explicitly. A success requires a proof of the original claim checked by Lean and Nanoda. Only the original statements go to theorem search. The literature, local proofs and known witnesses are kept separate.

## Results

At depth three, automatic search refuted **16 of 17 target claims**. All seven represented controls returned UNKNOWN. The [baseline](https://github.com/Arithmology/Adynatos/tree/a30b1a8/research/known_cubics) proved eight at depths three and six. Automatic search now closes eight of its nine misses. The table below reports only automatic search. See [the published proofs and what transfers](arguments.md).

| Group | Proved | Route used by the final proof |
|---|---:|---|
| Weighted affine cubics passing every modulus | 6 / 7 | Three quadratic norm descents and three contradictions from equal cubic norms |
| Selmer and Fermat | 2 / 2 | Integral lift and descent for Selmer, transport to a checked power theorem for Fermat |
| Prime and prime-square twists | 3 / 3 | Built-in cube descent |
| Three modular comparisons | 3 / 3 | Direct exclusion modulo 9 |
| Mixed products | 2 / 2 | Growth reduction |
| Represented controls | 0 / 7 | All returned UNKNOWN as expected |

[Paired norm search](transfer.md) recovered three previously assisted proofs directly from the equations. The basis choices, field arithmetic and cancellation theorems are supplied. The engine discovers and certifies the reductions. It also refuted six of twelve changed coefficients, all three equivalent rewrites and neither of two represented controls. Two further coefficients selected after freezing the search returned UNKNOWN.

**The remaining target is the equation at 71.** The [affine check](arguments.md#a-direct-test-of-the-affine-claim-at-71) identifies a conflict between two claims in the reference paper. Its integer status remains undecided here. The seven unweighted sums of three cubes form a separate study.

## Assisted results

The earlier [prime-parameter proof](tower.py) and [Cassels–Guy proof](surface_global.py) remain independently reproducible. These three roots duplicate the mathematical conclusions now reached automatically. They add no further exclusions.

| Root | Unrestricted equation excluded |
| --- | --- |
| `Check.primeA` | $125x^3+85y^3+68z^3=2$ |
| `Check.primeB` | $125x^3+265y^3+212z^3=2$ |
| `Check.casselsGuy` | $5x^3+9y^3+10z^3=12$ |

The first two proofs use a [parameter theorem](PrimeApplication.lean). If $q$ is 8 modulo 9 and an integer triple $u$ has cubic norm $N_{10}(u)=q$ with $1+g(u)$ nonzero modulo 3, then $125x^3+5qy^3+4qz^3=2$ has no integer solution. The proof constructs the three number fields and four power bases needed for the argument below. Neither $q$ being prime nor a bound on $x,y,z$ is required. At 71 the character sum is zero for the supplied generator. Its exported statement only certifies this cancellation.

The field diagram, four basis improvements and strategy for the exceptional primes were supplied during development. The generator searches for norm witnesses and emits Lean proofs. Only the exact statements that match the fixed inputs appear in `cubic_refutations`. The finite checks, field construction and proof assembly are independent of the disputed projective corollary.

## What the remaining cases taught us

[The new search](../../engine/norm_characters.py) looks for pairs of additive characters in finite rings. It learns candidates from lifts of roots at small primes. [PairedNorm.lean](../../lean/PairedNorm.lean) proves when character cancellation at individual primes extends to equal norms of any size. The general transfer assumes one primitive adjugate. Without this guard or a separate argument, the triples $(25,-23,10)$ in the order for 2 and $(31,0,0)$ in the order for 10 both have norm $31^3$ but their characters fail to cancel.

* **17 and 53.** [The ideal-class proof](compatibility.md) uses ideal classes to reduce all remaining primes to a table through 599. The finite check and the reduction from each original equation to an exceptional prime are separate Lean claims. Lean now proves vanishing on principal ideals given the four specified cubic bases. After the [common-prime reduction](Joint.lean) and [two generator proofs](SingleFields.lean), the [size certificate](Grid.lean) gives a strict bound below 600. The [prime-power transfer](Outside.lean) handles all small prime ideal classes away from 3 and 5. The [exceptional witnesses](Exceptional.lean) cover 3 and 5. The [field construction](LinkedFields.lean) discharges the last hypothesis.
* **71.** [The method-limit proof](precision.md) covers every projected residue pair modulo 5 and 9 with a primitive pair of equal norm. It also rules out gaining information by increasing the powers of those primes for the specified class of additive characters. The [exact image proof](precision.md#keeping-each-exact-image-separately) shows why even enforcing each coordinate restriction separately before projecting still fails. Even [eventually periodic tests of the norm](precision.md#when-the-shared-norm-is-retained-up-to-a-period) fail in every admissible ternary branch. The integer question remains open in this benchmark.
* **Cassels–Guy.** [The proof](cassels.md) requires two characters whose **sum** vanishes on principal ideals. The engine discovers the prime, filtration length, local constraints and four candidate pairs given two polynomial models and the precision. The field choices, character formulas, basis changes and reduction of the original equation were supplied. Lean checks the entire implication including the construction of the fields.

[ClassCoverage.lean](../../lean/ClassCoverage.lean) proves a general step for any number field. An additive character on a multiplicative domain of nonzero ideals vanishes throughout the domain if it vanishes on the principal ideals there and every prime ideal up to the Minkowski bound has a zero-valued representative of its class or inverse class. This includes primes outside the domain. The proof uses a small ideal in each class and factors it. Multiplying an arbitrary admissible ideal by a zero-valued representative of its inverse class then gives a principal ideal in the domain.

[The generator](../../engine/class_coverage.py) takes the degree, number of complex pairs and an upper bound on the absolute discriminant. It uses integer arithmetic to choose a cutoff. Lean verifies a strict upper bound one greater than this cutoff. The five [applications](coverage.py) give 2, 4 and 8 for the cubic fields and 599 and 388 for the degree-nine fields, **conditional on the supplied field data**. The prime-ideal witnesses, character laws and vanishing on principal ideals remain explicit hypotheses. A table of roots modulo rational primes alone does not establish these hypotheses. These auxiliary statements do not change the search score.

## Local norm certificates

[The search](../../engine/norm_exclusion.py) takes $T^3-sT^2+tT-u$ and a target $n$. It looks for a prime at which the norm of $a+bT+cT^2$ cannot equal $d^3 n$ for any integers $a,b,c$ and **any nonzero** $d$. [Lean](../../lean/LocalNorm.lean) cancels common factors of the prime before reducing the norm. This matters when $d$ is divisible by the test prime.

* For $T^3-7$ and $n=2$, the norm would force $2^2=1$ modulo 7.
* For $T^3+3T^2-3$ and $n=2$, the first digit permits 2. A second digit would force $2^2=1$ modulo 9. This fails as a general rule without the coefficient conditions. For $T^3-3$, the norm of $1+T$ is 4 and its square is 7 modulo 9.

[The index search](../../engine/cubic_index.py) changes generators separately at primes whose squares divide the discriminant. [Lean](../../lean/CubicIndex.lean) checks that the prime list is complete, the new generators meet the Eisenstein conditions and the coordinate changes are invertible at those primes. Failure to find a certificate gives no conclusion.

For 17 and 53, [the application](IdealApplication.lean) combines the two residue calculations with a [relation on ideals](../../lean/OrderProjection.lean). A witness consists of two generators for the relative norms of **the same ideal**. On a principal ideal each generator differs from an element norm by a unit. Squaring brings those units into the orders used by the characters. Doubling a character value in $\mathbb Z/3$ is injective, so each value is zero. No choice of generators for all ideals is assumed.

The two original equations each imply a precise disjunction given the tower and size bound. Either the required simultaneous lift fails or some small prime ideal lacks a zero-valued representative of its class or inverse class. The next reduction bypasses the need to lift the whole candidate. For 71 the character sum is already zero. The [replay](local_norm.py) reports all three separately from the benchmark.

## From separate roots to a common prime

Suppose $a^3=d$, $c^3=m$, $b=ac$, with the two successive cubic bases specified in [CubicRoot.lean](../../lean/CubicRoot.lean). If $p$ does not divide $3dm$, any roots $t^3=d$ and $s^3=dm$ modulo $p$ give a single degree-one prime in the common field. First evaluate $a$ at $t$, then $c$ at $s/t$. [The extension theorem](../../lean/ResidueMap.lean) checks that the chosen root satisfies the actual relative minimal polynomial and that the relative discriminant stays nonzero. The discriminant clears denominators of every integral element, so the evaluation extends to the full ring of integers.

[The transfer](../../lean/PrimeTransfer.lean) uses two elements of norm $p$ that vanish at the respective roots. Their ideals are exactly the relative norms of this common prime. The class argument now forces cancellation. The [generator](../../engine/prime_transfer.py) handles integral ratios and declines dependent radicands. Its certificates assume the linked field data. They do not prove existence of those data.

For 17 and 53, the [new implication](Joint.lean) checks the finite branch through 5, including 2 where dividing by $t$ is invalid. For every larger prime it suffices to prove two **independent** statements. Each root of $T^3-2$ must have a norm-$p$ generator vanishing at that root in the first order, and likewise for $T^3-10$ in the second order. The latter is a proper suborder. Both statements are proved below. The [audit](prime_lifts.py) also checks the common-prime implication for the pairs $(2,6)$ and $(-2,-14)$.

## Proving the individual generator claims

[The discriminant bound](../../lean/DiscrBound.lean) works with any rational basis of integral elements. For the two cubic fields the bases give bounds 108 and 300 on the absolute discriminants. Checking both possible numbers of complex pairs gives cutoffs 2 and 4. [The class proof](../../lean/FactorCover.lean) covers every integer norm through the cutoff by products of elements of prime norm. Every small prime ideal consequently contains a factor generating a maximal ideal, so is itself principal. [Both applications](BaseFields.lean) check the products.

The evaluation at the requested root determines a prime ideal of norm $p$. Take a generator and adjust its sign. For the second field we also need the generator in the smaller order. The [order search](../../engine/order_units.py) enumerates multipliers of norm one and builds integer matrices for changing coordinates after clearing the denominator. [Lean](../../lean/OrderAdjustment.lean) checks the matrix identities and that every eligible residue is covered. For the index-three order it finds $1$ and $-1+3w-w^2$. The identity misses the residue $(1,1,0)$ on its own. The same search also works for the index-two inclusion generated by the square of a cube root of 2.

[The resulting proofs](SingleFields.lean) give the prescribed norm-$p$ generators for **all primes above 5**, conditional only on the indicated cubic bases. The [combined replay](generators.py) removes both generator hypotheses from the earlier reduction. It leaves the linked tower, the strict bound below 600 and the class witnesses through 599. Only a closed proof of the original integer statement counts.

## Bounding the common field

[The product certificate](../../lean/TowerDiscr.lean) factors the trace matrix into a Kronecker product when the relative trace matrix has rational entries. The [generator](../../engine/tower_bounds.py) computes a conservative integer cutoff and Lean checks it at every possible signature. The initial bound for the cube roots of 2 and 5 would require coverage through 48,550.

[The replacement theorem](../../lean/IntegralStep.lean) lets an integral vector replace one basis element if the coefficient in the replaced direction is $1/q$. This divides the absolute discriminant by $q^2$. The [application](Grid.lean) uses four specified vectors with $q=3$. Their integrality and their coordinates **in each successive basis** are checked separately. For the last vector it suffices to prove its cube integral. This reduces the discriminant bound to $243000^2$ and the cutoff to 599. The proof does not require the enlarged basis to generate the full ring of integers.

The four replacement vectors are supplied in the application. Automatic discovery of those vectors is separate work.

## Passing from primes to prime powers

[The transfer for prime powers](../../lean/PairedNorm.lean) gives a sufficient condition for dropping primitivity. At a fixed prime $p$, suppose that for each root we have a lift of norm $p$ with the same character value $u$. Every element of norm $p^r$ then has value $ru$. A linear factor contributes $u$, its complementary quadratic contributes $-u=2u$ in the character group, and a scalar contributes zero while taking out three powers. The final unit contributes zero. If neither polynomial has a root, only scalars and units can occur. For $r=1$ the norm alone implies primitivity.

[The projection argument](../../lean/Projected.lean) applies this rule to two relative ideal norms. They have the same absolute norm. A generator can be moved into the required order when the adjustment preserves its norm. The proof checks equality of the resulting ideals.

The [latest replay](tower.py) checks the finite root pairs up to 599. Higher powers require an extra check only at primes with $p^2$ in range. For 2, 11, 17 and 23 each polynomial has one root. For 7, 13 and 19 neither has a root. [The resulting proof](Outside.lean) gives zero for every required class away from 3 and 5 under the field hypotheses. The construction below supplies the required linked fields. The bound applies only to ideal norms.

## Representing exceptional primes

[The inverse-class rule](../../lean/InverseIdeal.lean) starts with a prime ideal $P$ above $p$ and an element $x$ of $P$. Suppose the absolute norm of $x$ is $p^f n$ with $p$ not dividing $n$. If $P$ has norm at least $p^f$, then $(x)/P$ has norm $n$ and represents the inverse class. For $f=1$ the lower bound is automatic. For $f=2$ we rule out maps to the field of $p$ elements that kill $x$.

[The application](Exceptional.lean) uses $r=wt$ and $s=r^2/3$. The latter satisfies a monic cubic and is integral. [Two cubic norm forms](../../lean/CubicWitness.lean) check the witnesses below, including the denominator of $s$.

| Residue condition | Element | Signed norm | Norm after division |
| --- | --- | ---: | ---: |
| 3, $w=0$ | $t-w$ | −768 | 256 |
| 3, $w=1$ | $w-2r-1+s$ | 363 | 121 |
| 5, $a+2=0$ | $c-2-a$ | −2285 | 457 |
| 5, $a^2-2a-1=0$ | $a^2-2a-1+(a-a^2)c$ | −7775 | 311 |

At 3, $w^2(w-1)=0$ and $r,s$ vanish. When $w=0$, the relation for $t$ forces $t=0$. At 5, $c=0$ and the two factors multiply to zero. The quadratic factor has no root in the prime field. Each cofactor has prime-power norm in the verified range and is prime to 15. The four witnesses were found in a separate arithmetic search and supplied to the formal proof. The proof checks their coverage for all prime ideals under the stated tower hypotheses.

## Constructing the linked fields

[The general construction](../../lean/CubicBuild.lean) proves a monic cubic irreducible over a fraction field if it has no root after a suitable reduction of its integrally closed base ring. A hypothetical root would be integral and hence belong to that ring. A separate theorem constructs a power basis from such a root in any extension of degree three.

[The application](LinkedFields.lean) first constructs $K$ with $a^3=2$ and $L$ with $w^3=w^2+3w+3$. Neither polynomial has a root modulo 7. A residue map taking $a$ to 4 modulo 31 proves $X^3-5$ irreducible over $K$. Adjoin $c$ with $c^3=5$ to get $F$. Put $b=ac$. The embedding of $L$ sends $w$ to $(1+b+b^2)/3$, so $w^2-w-2$ maps to $b$. The tower law gives degree three over $L$.

The candidate relative generator is $(1+a)^2/w$. At a residue map modulo 37 with $b=7$ and $w=19$, its cubic polynomial has no root. This certifies the last basis. These finite checks prove statements about fields. The contradiction for arbitrary integers uses the ideal classes of the constructed field.

## The seven closest comparisons

These weighted equations change the coefficients in the sum of three cubes. In each case every finite collection of congruences has a common triple. This by itself says nothing about a single integer triple satisfying the equation. They form three groups, so seven instances should not be read as seven independent methods.

| Inputs | Equation | Reference and scope |
|---|---|---|
| equalA–C | $a(x^3+y^3)-2bz^3=b$ | [Lyczak, Mitankin and Uppal, §6, (6.1)](https://arxiv.org/pdf/2311.10008#page=22) with $(a,b)=(17,11),(17,29),(53,11)$. Each pair is coprime, congruent to $(17,11)$ modulo 18 and has all prime factors congruent to 5 modulo 6. |
| primeA–C | $125x^3+5qy^3+4qz^3=2$ | [Proposition 8.11](https://arxiv.org/pdf/2311.10008v4#page=34) claims impossibility for $q=17,53,71$. A [fixedness assumption](arguments.md#where-the-invariant-calculation-breaks) fails for all three. [Restoring the term](arguments.md#restoring-the-term-at-3) recovers the obstruction for 17 and 53 under the other local formulas. It cancels at 71. The independent [formal proof](PrimeApplication.lean) excludes 17 and 53. See the [direct check at 71](arguments.md#a-direct-test-of-the-affine-claim-at-71). |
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
lake build Mathlib.Combinatorics.Additive.CauchyDavenport Mathlib.NumberTheory.Padics.PadicVal.Basic
lake build Mathlib.NumberTheory.NumberField.ClassNumber Mathlib.Analysis.Real.Pi.Bounds
lake build Mathlib.NumberTheory.NumberField.Norm Mathlib.RingTheory.Ideal.Norm.RelNorm
lake build Mathlib.RingTheory.IsAdjoinRoot
lake build Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Algebra.Polynomial.SpecificDegree
lake build Mathlib.NumberTheory.Padics.Hensel
lake env python3 -BS theorems.py --depth 3 --cases research/known_cubics/cases.json --out "$out/benchmark"
lake env python3 -BS recheck.py "$out/benchmark"
lake env python3 -BS theorems.py --depth 3 --cases research/known_cubics/holdout.json --out "$out/transfer"
lake env python3 -BS recheck.py "$out/transfer"
lake env python3 -BS research/known_cubics/validate.py --holdout --out "$out/local"
lake env python3 -BS recheck.py "$out/local"
lake env python3 -BS theorems.py --depth 3 --cases research/known_cubics/frozen.json --out "$out/frozen"
lake env python3 -BS research/known_cubics/patch.py --out "$out/patch"
lake env python3 -BS recheck.py "$out/patch"
lake env python3 -BS theorems.py --depth 6 --cases research/known_cubics/cases.json --out "$out/deeper"
lake env python3 -BS recheck.py "$out/deeper"
lake env python3 -BS research/known_cubics/validate.py --out "$out/validation"
lake env python3 -BS recheck.py "$out/validation"
python3 -BS research/known_cubics/characters.py
lake env python3 -BS research/known_cubics/paired.py --out "$out/paired"
lake env python3 -BS recheck.py "$out/paired"
lake env python3 -BS research/known_cubics/coverage.py --out "$out/coverage"
lake env python3 -BS recheck.py "$out/coverage"
lake env python3 -BS research/known_cubics/local_norm.py --out "$out/local-norm"
lake env python3 -BS recheck.py "$out/local-norm"
lake env python3 -BS research/known_cubics/prime_lifts.py --out "$out/prime-lifts"
lake env python3 -BS recheck.py "$out/prime-lifts"
lake env python3 -BS research/known_cubics/generators.py --out "$out/generators"
lake env python3 -BS recheck.py "$out/generators"
lake env python3 -BS research/known_cubics/tower.py --out "$out/tower"
lake env python3 -BS recheck.py "$out/tower"
lake env python3 -BS research/known_cubics/surface_global.py --out "$out/surface"
lake env python3 -BS recheck.py "$out/surface"
lake env python3 -BS research/known_cubics/shadows.py --out "$out/limits"
lake env python3 -BS recheck.py "$out/limits"
lake env python3 -BS research/known_cubics/images.py --out "$out/images"
lake env python3 -BS recheck.py "$out/images"
lake env python3 -BS research/known_cubics/periodic.py --out "$out/periods"
lake env python3 -BS recheck.py "$out/periods"
~~~

The search audit records the route and proof root for each success. The validation audit has seven congruence statements, seven negated claims, six rational witnesses with denominators cleared, one projective check at 71 and two checks of the argument at 3 covering the algebraic assumption and finite arithmetic. The paired audit has five auxiliary statements. The input file names each actual conclusion, including the cancellation and the lost coordinate. The coverage audit checks five bounds and a conditional theorem on primes over 7 for Cassels–Guy. The tower audit has ten roots, including the two original integer exclusions. The surface audit has seven roots, including the original Cassels–Guy exclusion and checks that two weaker methods fail. The [local-only replay](filtration.py) exports three of those roots. Only the full replay certifies the original exclusion. The final three exports check five precision results, nine image results and four periodicity results. None adds an exclusion. The assisted proofs are counted only once in the automatic score.
