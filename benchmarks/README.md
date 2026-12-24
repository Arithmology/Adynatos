# Cooperative search

Adynatos takes Lean statements as input. For the [four descent examples](descent.json), the input contains no substitutions, orderings, descent measures or intermediate lemmas. Each has a nearby false control. The engine found a proof for every positive claim and left every control open.

| Input | Verified conclusion for positive integers | Witness for the false control |
|---|---|---|
| [1988 IMO problem 6](https://www.imo-official.org/problems/1988/eng.pdf) | If $a^2+b^2=k(ab+1)$ then $k$ is a square | $a=b=k=1$ satisfies the equation |
| [Markov–Hurwitz equation](https://encyclopediaofmath.org/wiki/Hurwitz_equation) in three variables | $a^2+b^2+c^2=kabc$ is impossible for $k\ge4$ | All variables equal one and $k=3$ |
| Four variables | $a^2+b^2+c^2+d^2=kabcd$ is impossible for $k\ge5$ | All variables equal one and $k=4$ |
| Reversed equation with cross terms | $kuvw=u^2+v^2+w^2+uv+vw+wu$ is impossible for $k\ge7$ | All variables equal one and $k=6$ |

The quotient in the first row is necessarily positive. Its formal statement denies the existence of a nonsquare positive quotient. The first two examples guided development. The last two test transfer of the same method. These are demonstrations of automation, with no claim of mathematical novelty or an estimate of performance on unseen problems.

## What Adynatos discovers

[Lean](../lean/Probe.lean) extracts polynomial trees from equalities between integers. The [search](../engine/jump.py) tries each variable as the parameter and both equation orientations. It looks for a symmetric polynomial in two to four other variables, monic quadratic in each. It considers at most five variables, total degree eight, and parameter lower bounds from one through twelve. It uses the first matching plan per claim.

Let $x$ be a largest positive coordinate and $P(x)=x^2+Bx+C$. Replacing $x$ by $-B-x$ keeps the equation true. Adynatos searches for another coordinate $y\le x$ with $P(y)<0$ and checks $B\le C$. It expands the inequalities using nonnegative gaps between sorted coordinates and the parameter’s distance from its proposed lower bound. Lean checks the expansions and covers every ordering, including ties.

The [descent proof](../lean/Jump.lean) shows the replacement is a smaller positive integer if $C\ne0$. A sum of positive integers cannot decrease indefinitely. When $C$ is always positive the equation has no solution. Otherwise the generated lemma says a solution forces a solution on the boundary where one coordinate vanishes. For the quotient example that gives $k=t^2$ for $k\ge2$. Testing the forbidden witness $t=1$ and using Grind closes the remaining case. The same intermediate lemma is also available on the false control, where it cannot close the goal.

## Cooperation and limits

The [three smaller examples](cooperation.json) test different exchanges of facts.

- In `squeeze`, Grind proves $a=b$ from $a\le b<a+1$. Rewriting lets the residue checker reject $a^2+a=1$ modulo two.
- In `both_branches`, one alternative fails modulo four and the other modulo seven. One unproved alternative keeps the parent open.
- In `joint`, subtracting the equations exposes a contradiction modulo three that neither equation has individually.

The previous engine at `2cc67e5` and standalone `grind` each solved zero of these seven selected claims. The cooperative search solved all seven. All seven false controls remained open. The [original](three_cubes.json) and [equivalent](three_cubes_exact.json) versions of the seven unrestricted cube problems all returned `UNKNOWN`. They do not have the monic quadratic structure used here. The earlier [verified limits of the cofactor and congruence tests](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#global-cofactor-test) still apply.

## Reproduce

From the repository root with the pinned Lean and mathlib environment, run the original holdout, the seven new examples, their controls and both cube formulations together.

```sh
run=$(mktemp -d)
lake env python3 -BS benchmark.py --out "$run/all" --cases benchmarks/holdout.json benchmarks/descent.json benchmarks/cooperation.json benchmarks/three_cubes.json benchmarks/three_cubes_exact.json
lake env python3 -BS recheck.py "$run/all/proofs"
```

The [structured example](structured.json) separately combines two verified factor assignment exclusions from the [existing arithmetic export](../examples/structured/Claims.lean). The second claim changes one alternative to a possible assignment, so the search leaves it open.

```sh
lake env python3 -BS theorems.py --cases benchmarks/structured.json --facts examples/structured --out "$run/reuse"
lake env python3 -BS recheck.py "$run/reuse"
```

Read `Steps.lean` for the generated descent theorems, `Claims.lean` for the final claims and `audit.json` for proof paths. If pretty-printed terms fail to elaborate on their own, the exporter records the rendering errors and recompiles the tactic proofs. Only the final audited and replayed proofs count.

## Integral descent by substitution

The [search](../engine/dilation.py) starts from polynomial equalities extracted by Lean. It looks for a coordinate that has the same residue $b$ modulo a prime $p$ in every modular solution. The [Lean checker](../lean/Dilation.lean) certifies that the coordinate has the form $p u+b$. The search substitutes, divides out the common coefficient and repeats. It needs no sign assumptions.

When the polynomial returns, the accumulated substitution has the form $x_i=s_i u_i+b_i$. The generated proof uses the height

$$H(x)=\sum_{s_i>1} ((s_i-1)x_i+b_i)^2.$$

Every summand of $H(x)$ is $s_i^2$ times the corresponding summand of $H(u)$. A solution of positive height would give a smaller one of positive height. [Well-founded descent](../lean/Jump.lean) therefore forces every solution to have height zero. The resulting lemma must still imply the requested conclusion.

The search considers two to four integer variables, degrees three through eight, at most 24 initial terms and at most 32 after substitution. Each chain uses one of 2, 3, 5 or 7 for at most six rounds. If the prime forces no coordinate or the substitution leaves no common factor to divide out, the search tries the prime squared. Both tests are subject to a limit of 1,024 residue assignments each. It stops at the first return. A partial chain supplies no theorem.

| [Example](dilation.json) | Result | Witness against the nearby false claim |
|---|---|---|
| $x^3+2y^3+4z^3+4xyz=0$ | Only the origin | $(1,0,-1)$ |
| $x^3+2y^6+4z^6=0$ | Only the origin | $(-2,0,1)$ |
| $(x+1)^3+2y^3+4z^3=0$ | $x=-1$ | $(-1,0,0)$ |
| $x^4+2y^4=4z^4+8w^4$ | Only the origin | $(1,0,1,0)$ |

The previous engine at `980a69e`, standalone Grind, Grind with suggestions and Aesop each proved zero of the four examples. Lean and Nanoda verified all four generated proofs. No configuration proved a false control. These are development examples. The [cube pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#global-descent) explains why the corresponding chains stop there.

```sh
run=$(mktemp -d)
lake env python3 -BS benchmark.py --out "$run/all" --cases benchmarks/dilation.json benchmarks/three_cubes.json benchmarks/three_cubes_exact.json
lake env python3 -BS recheck.py "$run/all/proofs"
```

## Descent on sums of cubes

The [search](../engine/cube_descent.py) looks for three pure cubes with two coefficients equal in absolute value. It removes common content and chooses signs so the equation reads $A(x^3+y^3)=Bz^3$. Multiplication by $A^2$ gives $X^3+Y^3=kz^3$ with $k=A^2B$. The search tries a prime or prime square $k>2$ with prime base at most 1,024. It checks that cubing is invertible modulo that prime and that $k$ reduces to 2, 4, 5 or 7 modulo nine.

The [Lean proof](../lean/CubeDescent.lean) shows $z=0$. A common prime dividing both summands also divides $z$ and can be removed. For coprime summands, reduction modulo nine gives two cases. When $3$ divides $X+Y$, use $(X^2-XY+Y^2)/3$. Otherwise $3$ divides $X-Y$ and we use $X^2-XY+Y^2$. In either case the resulting norm is a cube. Its integral parametrization gives three pairwise coprime factors. Assigning the prime power to one factor produces another solution with strictly smaller nonzero $|z|$.

The conclusion needs a separate contradiction, such as $z\ne0$ in the input. [Tests](../test_cube_descent.py) include a case without that premise and the solvable coefficients 2 and 7.

## Exhaustive arithmetic cases

The [six new claims](exhaustive.json) give the search integer equations without suggested factors, inequalities or cases. The previous engine at `9f225e7` closed none. The new search proved all six. Lean and Nanoda also verified witnesses for the six nearby false claims separately. These examples guided development.

| Equation proved impossible | First necessary split | Target and solution for the control |
|---|---|---|
| $x^3+y^3=29$ | $x+y\mid29$ | $28$ at $(1,3)$ |
| $x^4-y^4=31$ | $x-y\mid31$ | $65$ at $(3,2)$ |
| $x^2+23y^2=29$ | $-1\le y\le1$ | $27$ at $(2,1)$ |
| $x^3+y^3+(x+y)z^2=13$ | $x+y\mid13$ | $10$ at $(1,1,2)$ |
| $xy(x^2+y^2+z^2)=13$ | $x\mid13$, then $y\mid13$ | $12$ at $(1,2,1)$ |
| $x^2y^2-x^2-y^2=108$ | $x-1\mid109$ | $104$ at $(2,6)$ |

All six equations have solutions separately modulo every integer from 2 through 74. For instance, in the fourth-power example the four signed differences are $1,-1,31,-31$. Substitution gives four cubic equations. Modulo 7 eliminates the first two, and modulo 29 eliminates the other two. Checking only one modulus on the original equation would miss this argument.

The [search](../engine/exhaustive.py) tries $f=0,\pm1,\pm y$ for each other coordinate $y$. When $P(f)=c$ is a nonzero constant it computes $P(x)=(x-f)Q+c$. Every integer root has $x-f\mid c$. [Lean](../lean/Exhaustive.lean) checks the identity, both signs of every divisor and the substitutions. For definite diagonal quadratics, completing squares yields a finite interval. Leaves can use inequalities, consecutive squares, shared residues or an existing norm descent. The [regression test](../test_exhaustive.py) also combines two separate norm descents after splitting a zero product.

For $x^2+Bx+C=0$, one integer root $x$ gives another $z=-B-x$. If both magnitudes exceed a nonnegative integer $t$, then

$$|C|-|B|+1 \ge (|x|-1)(|z|-1) \ge t^2.$$

The search completes squares in $sB+C$ and $sB-C$ for $s=\pm1$ to prove $|C|<|B|+t^2-1$. The [smallRoot lemma](../lean/Exhaustive.lean) then guarantees a root in $[-t,t]$. Either root suffices because the search excludes every value in this interval for the same equation, with the other coordinates unchanged. The original root can lie outside the interval.

For repeated Vieta jumps the search chooses a solution minimizing $|x|+|y|+|z|$. Write the equation in the largest eligible coordinate as $f(z)=z^2+p y z+c=0$, with $|y|\le|z|$. If $|y^2+c|<|p|y^2$, then $f(y)f(-y)<0$. The other integer root lies strictly between $-|y|$ and $|y|$, contradicting minimality.

The [descent rule](../engine/exhaustive.py) tries this argument on a sum of signed squares and a constant with a mixed term $rxyz$ or $rx^2yz$. In the first case all three square coefficients must be units. In the second, only $y$ and $z$ need unit coefficients. A threshold $t$ costs at least $2t-1$ signed substitutions per coordinate. Search shares the remaining nodes equally among the three coordinates, allowing thresholds up to 27 with 160 nodes. It still tries thresholds through six for partial traces. Boundary cases can also use a definite binary quadratic or a residue check through modulus 32 with up to 1,024 assignments. [Lean](../lean/Exhaustive.lean) checks every ordering, the strict inequality and all boundary cases.

The driver tries equations with up to four binders and 24 terms, subject to the polynomial reader’s degree limit of eight. Each search tries up to 160 nodes. Divisor lists use $0<|c|\le256$ and at most 16 values. Intervals have at most 12 values. Hitting a limit leaves the branch open. These limits place no bound on the solutions covered by a proof.

```sh
run=$(mktemp -d)
lake env python3 -BS benchmark.py --out "$run/cases" --cases benchmarks/exhaustive.json
lake env python3 -BS recheck.py "$run/cases/proofs"
```

## Descent with variable divisors

The [nine examples](quotients.json) provide only Lean statements. Adynatos proved six at depth three. The previous engine at `727c00c` proved none from these statements. Lean and Nanoda checked all six proofs. Standalone Grind, Grind with suggestions and Aesop each solved zero. These examples guided development and give no estimate of success on unseen problems.

| Problem | Result | Counterexample to the paired false claim |
|---|---|---|
| [IMO 2007 problem 5](https://www.math.olympiaadid.ut.ee/eng/archive/imo/imo2007/imo07eng.pdf#page=2) | $4ab-1\mid(4a^2-1)^2$ forces $a=b$ | $(1,1)$ |
| [IMO 1988 problem 6](https://www.imo-official.org/problems/1988/eng.pdf) | $(a^2+b^2)/(ab+1)$ is a square whenever integral | $(1,1)$ |
| [Product divisor](https://yanyauc.com/teaching/olympiad/20200824_VietaJumpPolynomials_HANDOUT.pdf#page=5) | $(a^2+b^2+1)/(ab)$ must equal three whenever integral | $(1,1)$ |
| $x^2-34y^2=-1$ | Impossible | $(5,1)$ |
| $146y^2-x^2=17$ | Impossible | $(12,1)$ |
| $x^2+17=221y^2$ | Impossible | $(14,1)$ |
| $x^3+y^3=z^3$ | Unknown to the engine | $(1,1,1)$ |
| [Fermat's fourth power problem](https://www.math.toronto.edu/mathnet/plain/questionCorner/fermat4.html) $x^4+y^4=z^2$ | Unknown to the engine | $(1,1,1)$ |
| [Selmer's cubic](https://kconrad.math.uconn.edu/blurbs/gradnumthy/selmerexample.pdf) $3x^3+4y^3+5z^3=0$ | Unknown to the engine | $(1,1,-1)$ |

The first three problems and both Fermat problems use positive integers. The three binary norm equations use arbitrary integers. Selmer's problem excludes the origin. All nine false claims stayed open. Their counterexamples were checked separately and were unavailable to search.

[Lean](../lean/Probe.lean) extracts integer divisibility hypotheses. For $D\mid F$ with $D=Aab+e$ positive on the positive quadrant, the [search](../engine/quotient.py) tries $M=1,a,b,a^2,ab,b^2$. It seeks an integer polynomial identity $MF=N+DT$ leaving $N=a^2+b^2+hab+c$. A witness $F=Dw$ gives $N=D(Mw-T)$. This introduces a solution-dependent integer $k=N/D$. The search attempts quadratic descent on $N-kD=0$ and checks the remaining small quotients. Only the implication from the input to the lifted equation is needed.

For the 2007 problem the search picked $M=b^2$ and obtained $N=(a-b)^2$. Replacing a largest coordinate $a$ by $(4k+2)b-a$ descends for $k\ge1$. The other case forces $a=b$. For the 1988 problem the earlier benchmark supplied the quotient as an extra variable. Here the engine must introduce it.

For $Ax^2+C=By^2$ with positive coefficients, the engine looks for $r^2-ABs^2=1$ with $1\le s\le256$ and $r>1$. On nonnegative coordinates the [Lean proof](../lean/Quotient.lean) uses

$$y'=\frac{y^2+ACs^2}{ry+Asx}=ry-Asx,\qquad x'=|rx-Bsy|.$$

Conjugate factors prove exact division. The new point satisfies the same equation, with $0<y'<y$ for $y\ge m$ if $ACs^2<(r-1)m^2$. The search checks $m\le32$ and accounts for every smaller positive height using consecutive squares or negativity. The three proofs used $(r,s,m)=(35,6,2),(145,12,5),(1665,112,12)$. A missing unit or uncovered height ends this attempt.

If that search fails, the [quotient search](../engine/quotient.py) tries
up to 64 Euclidean steps. Starting with absolute coordinates, write the
equation as $ax^2-bxy-cy^2=n$ with $x\ge0$ and $y>0$. For
$f(t)=at^2-bt-c$, the search takes the integer part $q$ of its positive
root. The [Lean checker](../lean/Quotient.lean) checks that $f(0)$ and
$f(q)$ lie strictly below both zero and $n$, while $f(q+1)$ lies strictly
above both. This forces $qy<x<(q+1)y$.

Substituting $(y,x-qy)$ gives a smaller positive second coordinate.
The new coefficients are $(-f(q),2aq-b,a,-n)$. Returning to the same
four coefficients after one or more steps proves infinite descent.
An equality at a boundary or an unfinished sequence gives no proof.

```sh
run=$(mktemp -d)
lake env python3 -BS benchmark.py --out "$run/all" --cases benchmarks/quotients.json benchmarks/three_cubes.json benchmarks/three_cubes_exact.json
lake env python3 -BS recheck.py "$run/all/proofs"
```

The combined run has 23 claims and nine controls. Fourteen claims are the two formulations of the seven cube problems. See the [tangent search](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#integral-tangent-moves) for what the engine can certify about moves on these cubics.

## One hundred impossibility problems

The [frozen batch](impossible100.json) contains 100 distinct claims over the integers. Every claim has an independent impossibility result. The input supplies only the mathematical declaration. Search gets three rounds per problem, with no supplied facts. The comparison runs Lean's `grind` and `aesop` on exactly the compiled propositions, separately from Adynatos.

### Three-round results

Adynatos compiled all 100 declarations and proved **80**. The remaining **20** returned `UNKNOWN`. All 80 proofs passed Lean, Nanoda and replay against the original batch. Nanoda checked 39,245 exported declarations. Neither standalone tactic closed a case. Adynatos proved zero of the 100 matched false claims.

The [signed root bound](#exhaustive-arithmetic-cases) added nine proofs from table 7.8 to the 19 previous results at `2ff9ba3`. The search excluded all 53 branches using intervals of radius one to three. These cases guided development. The seven homogeneous cubic proofs and twelve negative Pell proofs still pass.

The [quadratic divisor search](../docs/reference.md#cooperative-search) retained all 28 proofs from `1020e8d` and added 12 from table 7.3 and one from table 7.10. These cases also guided development. Including the Jacobi symbol proofs from mathlib increased the compressed proof export from 4.7 MiB to 37 MiB.

The [norm factor search](../docs/reference.md#cooperative-search) retained all 41 proofs from `d634389` and added four from table 7.10 and eleven from table 7.11. These cases guided development. Two of the new proofs choose a different factor depending on the parameter's residue. The compressed proof export is 38 MiB.

[Repeated Vieta descent](#exhaustive-arithmetic-cases) retained the 56 proofs from `c053e94` and closed all nine remaining cases in table 7.8. Those cases guided development. Lean checked 107 signed boundary cases across the nine proofs.

[Euclidean quotient cycles](#descent-with-variable-divisors) retained the
65 previous proof plans and closed the four remaining negative Pell cases.
For $D=205,386,466,562$ the first quotient leads to a loop of 8, 12, 22
and 18 steps respectively. These cases guided development. A
[separate regression](../test_quotient.py) checks that the proof of
$5u^2+4=41v^2$ being impossible uses the generated lemma. Replacing 4
with 9 admits $(u,v)=(20,7)$ and the search leaves the claim open.

[Shifted divisors of sums of two squares](../docs/reference.md#cooperative-search)
retained all 69 proof plans from `1d928d2` and added two proofs from table
7.3 and three from table 7.10. Three of the five need the residue six
modulo eight. One uses both $1-x$ and $1+x$ to cover the possible signs.
These cases guided development. [Separate regressions](../test_norm_factor.py)
check both arguments and nearby solvable equations.

Stronger residue checks retained the 74 proof plans from `e18f3d1`.
In table 6.1, [descent](#integral-descent-by-substitution) modulo nine
forces all three coordinates to be multiples of three. In table 7.10,
[odd quotients of shifted divisors](../docs/reference.md#cooperative-search)
close the last two cases. One combines residues modulo four and nine.
The other uses residues modulo 64. These three cases guided development.

The [cubic reduction](../docs/reference.md#a-square-and-a-cube) retained all 77
proof plans from `d08686c`. It closed $y^2+y=x^3-n$ for $n=3,4,5$ in
table 7.3 by completing the square and excluding 13 possibilities across
the three equations. These cases guided development. A [separate
regression](../test_cubic.py) checks a shifted and scaled equation and
its solvable control.

### Selection

The first 84 equations come from [Ashleigh Ratcliffe, *A systematic approach to Diophantine equations*, v3](https://arxiv.org/abs/2404.08719v3). Each key names a table, a data row and an equation column, starting at one. For example, `t73_r2c1` denotes table 7.3, second row, first equation column. The equations retain their original domains. For table 6.1 we require a nonzero triple. For table 7.5 we test the implied impossibility over integers.

| Source | Problems | Proved | Unknown | Selection |
|---|---:|---:|---:|---|
| [6.1, p. 358](https://arxiv.org/pdf/2404.08719v3#page=358) | 10 | 8 | 2 | Cubics from exercises 6.3 and 6.5 |
| [7.3, p. 388](https://arxiv.org/pdf/2404.08719v3#page=388) | 18 | 17 | 1 | All almost Weierstrass equations |
| [7.5, p. 392](https://arxiv.org/pdf/2404.08719v3#page=392) | 16 | 0 | 16 | All genus one equations |
| [7.8, p. 393](https://arxiv.org/pdf/2404.08719v3#page=393) | 18 | 18 | 0 | All Vieta jumping problems |
| [7.10, p. 397](https://arxiv.org/pdf/2404.08719v3#page=397) | 10 | 10 | 0 | All linear transformation problems |
| [7.11, p. 400](https://arxiv.org/pdf/2404.08719v3#page=400) | 12 | 11 | 1 | All quadratic form reductions |
| Negative Pell | 16 | 16 | 0 | First 16 qualifying discriminants after 34 |

For $x^2-Dy^2=-1$ take squarefree $D>34$ with no prime factor congruent to 3 modulo 4 and an even continued fraction period for $\sqrt D$. The [period criterion](https://www.math.toronto.edu/~eknight/Pell.pdf#page=1) rules out integer solutions. [The test](../test_manifest.py) independently recomputes the selection. The example $D=34$ already occurs in the development suite. These 16 are instances of one family. The overall score measures coverage on this selection alone.

### Reproduce

```sh
run=$(mktemp -d)
cases=benchmarks/impossible100.json
python3 -BS manifest.py compile_manifest "$cases" --batch > "$run/compiled.json"
lake env python3 -BS manifest.py manifest "$cases" --batch --out "$run/proofs"
lake env python3 -BS manifest.py verify "$cases" --batch --out "$run/proofs"
lake env python3 -BS -m benchmarks.impossible100 "$run/checks"
lake env python3 -BS manifest.py manifest "$run/checks/controls.json" --batch --out "$run/controls"
```

The [control generator](impossible100.py) changes the constant term of each equation $P=0$ to obtain $P(x)=P(1,\ldots,1)$. Lean checks all 100 witnesses outside search. The controls must all remain `UNKNOWN`. Read `proofs/audit.json` for individual search outcomes and `checks/baselines.json` for the cases closed by each standalone tactic.

## Transfer to 80 additional problems

The [second batch](transfer100.json) keeps the 20 unresolved declarations from `db2ec95` and adds 80. Commit `08822dc` froze the inputs before either run. The two versions compiled identical statements and used three rounds with no supplied facts. Count the additions separately to measure transfer. The carryovers were selected because the newer engine had already missed them.

| Group | Cases | Proved at `2ff9ba3` | Proved at `db2ec95` |
|---|---:|---:|---:|
| Mixed catalogue | 40 | 0 | 3 |
| Fourth-power differences | 10 | 0 | 0 |
| Markoff surfaces | 10 | 0 | 1 |
| Rational cube sums | 10 | 0 | 0 |
| Negative Pell equations | 10 | 0 | 10 |
| **New problems** | **80** | **0** | **14** |
| Carried forward | 20 | 0 | 0 |
| **Full batch** | **100** | **0** | **14** |

Ten of the 14 new proofs use quotient cycles. Outside Pell, the engine closed four of 70. Comparing sets of nonconstant monomials after expansion, we ignore coefficients and allow variable renaming. The engine proved 11 of the 23 additions with a familiar set and three of the 57 with a new set. Those three proofs cover two of 28 new sets. `rat_27090` uses shifted divisors. `rat_27226` and `rat_27227` use a quadratic norm and differ by one sign.

Lean and Nanoda verified all 14 proofs. Replay checked each against the original input. Neither standalone tactic closed a case. All 100 matched controls remained open. The all-ones construction yields 89 distinct control polynomials up to scaling, signs and permutations.

### Subsequent development

The [Vieta search](#exhaustive-arithmetic-cases) retained all 14 proof plans from `9c29f8c` and proved impossibility for the remaining nine Markoff surfaces. The second batch now has **23 proved and 77 unknown**. The first batch remains at 80 proved. These nine examples guided the change. The table above preserves the initial transfer measurement. Coverage on the 57 additions with new sets of monomials remains at three.

The new thresholds range from 8 to 26. Of 909 signed branches, 24 need modulus 23. Lean and Nanoda verified the proofs and replay matched both runs to their frozen inputs. Neither set of 100 matched controls received a proof. [Separate tests](../test_exhaustive.py) cover a threshold of seven, a quartic requiring modulus 25 and two solvable controls.

The [cube descent](#descent-on-sums-of-cubes) retained all 23 proof plans from `8798f95` and closed the ten rational cube sums. This brings the second batch to **33 proved and 67 unknown**. Among the 57 additions with new sets of monomials, coverage rose from 3 to 13 examples and from 2 to 3 of the 28 distinct sets. All ten gains use the same set. The first batch remains at 80 proved. Lean, Nanoda and replay passed for both batches. Neither set of 100 matched controls received a proof.

The [quadratic search with a parameter](../docs/reference.md#quadratic-forms-with-a-parameter) retained all 33 plans from `b065d94` and added 19 proofs across 13 sets of monomials. The second batch reached **52 proved and 48 unknown**. Eighteen gains are catalogue additions. The other, `t711_r10c1`, also raised the first batch from 80 to 81. Of the 57 additions with new sets of monomials, coverage rose from 13 to 30 examples and from 3 to 13 of the 28 distinct sets. These cases guided development. Both batches passed Lean, Nanoda and replay. Neither set of 100 matched controls received a proof.

The [divisor cover](../docs/reference.md#combining-divisor-obstructions) retained all 52 plans from `4f28770` and proved seven more catalogue problems, bringing the second batch to **59 proved and 41 unknown**. Coverage of the 57 additions with new sets of monomials rose from 30 to 37 examples and from 13 to 19 of the 28 distinct sets. The first batch stayed at 81. Both batches passed Lean, Nanoda and replay. Neither set of 100 matched controls received a proof.

These seven problems guided development. On a separate set of 30 targeted variants, `917616b` proved zero and the divisor cover proved 13. The variants changed a multiple of the selected divisors, a quadratic coefficient with its constant term, or the constant alone. All 30 matched controls with a solution at $(1,1,1)$ remained open.

### Selection of the 80 additions

Every addition has a solution to the polynomial congruence for every modulus from 2 through 64. For homogeneous equations the residue vector can be chosen primitive modulo each prime. An integer required to be nonzero may reduce to zero. No addition repeats an original or another addition up to overall scaling, permutations and sign changes of variables.

The size $H$ sums $|c|2^d$ over monomials of coefficient $c$ and total degree $d$ after expanding and moving all terms to one side. The median rose from 30 in the first batch to 83 in the additions. Size and the modular screen are proxies for difficulty.

- `rat_` keys give the [v3 TeX source](https://arxiv.org/src/2404.08719v3) line in `SystematicApproachExamples.tex`. Take the [catalogue](https://arxiv.org/pdf/2404.08719v3#page=473) entries marked “No solutions” in two or three variables with $H\ge31$. Exclude eight repeats, one row with inconsistent size, one failing the modular screen and one admitting $(-3,-1,-2)$ on [page 474](https://arxiv.org/pdf/2404.08719v3#page=474). This leaves 40.
- `quartic_` uses all ten equations from [Table 6.22](https://arxiv.org/pdf/2404.08719v3#page=386), in order, with $xyz\ne0$.
- `markoff_` uses $x^2+y^2+z^2-xyz=4-2v^2$ for the first ten odd primes $v\equiv1,3\pmod8$ by [Ghosh and Sarnak, Proposition 8.1(i)](https://arxiv.org/pdf/1706.06712#page=23).
- `cubes_` uses the first ten primes $p\ge5$ congruent to 2 or 5 modulo nine. A solution of $x^3+y^3=pz^3$ with $z\ne0$ would express $p$ as a [sum of two rational cubes](https://sites.math.duke.edu/~dasgupta/papers/Sylvester.pdf#page=1).
- `pell_` continues the original selection beyond 674, taking the first ten with even period longer than the previous maximum of 22. The new periods range from 26 through 50.

### Reproduce the transfer run

Use the [same commands](#one-hundred-impossibility-problems) with `cases=benchmarks/transfer100.json` and add `--transfer` to the `benchmarks.impossible100` command. For the historical comparison, pass the same file by absolute path in both checkouts. An all-`UNKNOWN` result has no proofs to replay.

## Held-out test on thirty open curves

Adynatos-research holds [a test frozen before its one run](https://github.com/Porismo/Adynatos-research/blob/main/heldout/open34/README.md). Its claims are the 30 equations in two variables of size at most 34 that were open until 2026, when Bogdan Grechuk and Eugene Go [proved](https://arxiv.org/abs/2610.18916) that none of them has an integer solution. None of them guided development.

At `64bae31`, with its defaults of three rounds and no supplied facts, Adynatos proved none of the 30 equations and none of their 30 controls. `grind`, `grind +suggestions` and `aesop` proved none either. The paper's proofs use quadratic identities for 25 of the equations and cubic reciprocity for the other 5. [The results](https://github.com/Porismo/Adynatos-research/blob/main/heldout/open34/README.md#results) give every equation's outcome, the timings and the outputs of the run.

The [quadratic identity search](../docs/reference.md#quadratic-identities-on-cubic-curves) implements the paper's argument and was written after reading it. [A rerun as a known set](https://github.com/Porismo/Adynatos-research/blob/main/known/open34/README.md), with the same commands at `64abc68`, proved 15 of the 30 equations and none of the controls. Its report says what was known before the run and why the search misses each of the 10 other equations that the paper settles with quadratic identities. The search then learned to prove the sign of $H$ through the curve and to pair identities, two steps written for seven of those 10. [A second rerun](https://github.com/Porismo/Adynatos-research/blob/main/known/open34-pairs/README.md), at `a2b6040`, proved 21 of the 30 equations and none of the controls.
