# Adynatos · Seven sums of three signed cubes

**No unrestricted case was settled.** The theorem search returned UNKNOWN for 114, 390, 627, 633, 732, 921 and 975 in both formulations. The list agrees with [Booker and Sutherland](https://arxiv.org/abs/2007.01209) and the [current summary of the problem](https://en.wikipedia.org/wiki/Sums_of_three_cubes).

**One verified result rules out fixed modular tests.** For each target and every finite list of positive moduli, a single integer triple passes all those congruences simultaneously. Its three absolute values can exceed any prescribed bound. The triple can depend on the list. There is no claim of an exact integer solution.

The [exhaustive refutation experiment](../../research/refutation/README.md#three-cubes) covers every triple with $|x+y+z|\le 48$ and excludes additional residue classes at all sizes. For each of the seven, a checked limit theorem proves that any finite enlargement of these two kinds of tests leaves arbitrarily large totals.

The [Gödel experiment](../../research/godel/README.md) extends this result to a single compatible family across all moduli. It also checks what adaptive residue queries can establish about an integer lift.

The [integer obstruction experiment](../../research/offsets/README.md) excludes arbitrarily large fixed coordinates on which the remaining two cubes have compatible solutions at every modulus. It also certifies candidates that survive every power of every prime dividing the residual. Each of those candidates fails at a prime outside the residual.

The [automatic reduction](../../research/reductions/README.md#three-cubes) derives the three pair sums from coefficients alone. It leaves two unbounded cases per target. Even with the new inequalities enforced exactly, both signs survive every finite collection of fixed congruences on the product and square identities.

## Integrality and coverage

**All seven remain UNKNOWN.** The [projection trial](ProjectionTrial.lean) proves a condition for every signed solution and all three choices of pair. Put $s=x+y$. For every integer $m$, nonzero integer $n$ and common divisor $g$ of $s,n$, write $R=(nz-ms)^3-kn^3$. Then

$$sg^2 \mid R,\qquad |sg^2|\le |R|.$$

The [search](../../engine/projection.py) finds the pair factor and proves by descent that $a^3=kb^3$ forces $a=b=0$. This prevents $R=0$. The full set of checks for a pair is equivalent to $s\mid z^3-k$ by taking $m=0,n=g=1$ in the reverse direction. For each target a checked non-solution passes every projection and agrees with the target modulo 9. For 114 one such triple is $(-91,-79,74)$. Its error is $-841500$, so even a test modulo 7 rejects it. This example tests the projections in isolation.

The [scale trial](ScaleTrial.lean) starts from the [two points per target](points.json). The engine searches tangent directions and produces polynomials $D,X,Y,Z$ with $X^3+Y^3+Z^3=kD^3$. A strict division gap rules out $D(t)\mid X(t)$ for **every integer parameter** $t$ in each selected family. For any positive modulus and any bound, the [witness proof](ScaleWitness.lean) finds a parameter where the reduced denominator exceeds the bound and is coprime to the modulus.

These families need not contain every point. The same exclusion holds for 3 and 6 alongside checked integer representations. The trial also proves that the original equation is equivalent to a single cube or the exact divisor and square conditions at denominator one. The arbitrarily large scaled witnesses leave this last case open.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/scale_trial.py --out "$run/families"
lake env python3 -BS recheck.py "$run/families"
lake env python3 -BS pilots/three_cubes/projection_trial.py --out "$run/projections"
lake env python3 -BS recheck.py "$run/projections"
```

## Isolated roots with an unbounded quotient

**All seven targets remain UNKNOWN.** The [pilot](isolated_trial.py) applies the [general root test](../../engine/root_obstruction.py) to every signed factorization. From $s^3-K=3ab(a+b+2s)$ it derives

$$(6ab+3b^2+6bs)^2=F,\qquad F=9b^2(b+2s)^2+12b(s^3-K).$$

For any positive odd $d$ dividing both $s$ and $b-n$, the right side is congruent to $R=9n^4-12nK$ modulo $d$. The engine finds a class of $d$ modulo $4|R|$ where the Jacobi symbol of $R$ is $-1$. This excludes **every integer root** at that input. For $K=114,n=1$ the class is $d\equiv7\pmod{5436}$. The generated test also permits other remainders and divisors.

The [family proof](IsolatedTrial.lean) exhibits unbounded exclusions for each sign and each of the three slopes $m/n=1,2,5/2$. Search tests scale choices modulo 16 when selecting examples. For the third slope it uses $10/4$ if $5/2$ fails that test. The scale choice never restricts the general necessary condition. Set

$$h=x^3-K,\quad t=x+hz,\quad B=1+3x^2z+3xhz^2+h^2z^3,\quad b=nB,\quad s=mB+t.$$

Then $t^3-K=hB$ and $(ns-mb)^3-n^3K=jb$ with $j=n^2h$. Taking $d\mid m+x$ and $d\mid z$ puts the pair in the desired congruence classes. The proof makes $d,b,j$ simultaneously arbitrarily large, with $3b\mid s^3-K$ and all earlier centered quotient, distance and quadratic inequality tests satisfied. The positive real root lies strictly between $(b+2s)/100$ and $b$. Thus the exclusion works where the missing root grows proportionally to its linear coefficient. It needs no neighboring solutions.

These 42 families do **not** exhaust all splits. A solution outside the selected congruences, or with no detected negative symbol, is still possible.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/isolated_trial.py --out "$run/isolated"
lake env python3 -BS recheck.py "$run/isolated"
```

## When the quadratic root grows proportionally

**All seven remain UNKNOWN.** For each signed target $K$, each of the slopes $m/n=1,2,5/2$, and every integer quotient $j$, the [pilot](slope_trial.py) gives an explicit limit on clustering. Write

$$t=ns-mb,\qquad t^3-n^3 K=jb,\qquad R=t^3-n^3 K.$$

The [conversion proof](SlopeTrial.lean) starts at $s^3-K=3ab(a+b+2s)$. Expanding the cube proves that $j$ is integral. Negating $K,s,a,b$ together makes $t$ nonnegative when needed. Both signs are checked. Every solution maps into **each** slope, with a quotient that can depend on the solution. No quotient bound or approximation to $s/b$ is assumed.

With $y=n^2ja$, the [general search](../../engine/root_spacing.py) receives the expanded form of

$$3y^2+3n((n+2m)R+2jt)y-n(m^3R^2+3m^2jtR+3mj^2t^2+j^3)=0.$$

The three discriminants in $y$ have leading terms $93t^6$, $321t^6$ and $8184t^6$. The generated theorems bound the number of distinct $t$ with roots in $[T,T+H]$ by **three**, for $T\ge N$ and $T>WH^9$. For instance, for slope 1,

$$N=1+24|j|+31|K|,\quad W=4(1+15624j^2+11532|j|^3)(2\cdot93\cdot31+1).$$

For any positive integer $H$, every block of $4H$ consecutive inputs starting at $T\ge N$, $T>W(4H)^9$ contains $H$ consecutive inputs without a hit. This leaves isolated roots and the possibility that the quotient grows with the input. The theorem does not bound the combined count across all quotients.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/slope_trial.py --out "$run/slopes"
lake env python3 -BS recheck.py "$run/slopes"
```

## Which unbounded quadratic families can be eliminated?

**All seven targets remain UNKNOWN.** For either sign of each target the [proof](RootTrial.lean) excludes an unbounded family in quotient class 0. These pairs pass the earlier distance and divisor checks. The proof also gives a limit on the two new inequalities. When $s\ge65536$ and $0<b\le2s$, both hold automatically. This includes every such pair in quotient classes 1, 2 and 3.

Write the [exact equation](../../Product.lean) as

$$a(a+B)=N,\qquad B=b+2s,\qquad N=(s^3-K)/(3b).$$

The [pilot](root_trial.py) asks the [general search](../../engine/quadratic_gap.py) to discover bounds for two polynomial equations. The resulting necessary conditions involve no unknown root $a$.

1. For any positive integer $p$ with $R=pB-N\ge0$ integral, $B\le p^2+R$. One can take $p=\lceil N/B\rceil$.
2. For **every** factorization $s^3-K=3nUV$ and ratio $db=eU$ in positive integers, let $r=e(U-V)+2ds$. If $r>0$, then
   $$V<n^2d^5+nd^2r.$$
   Here $r$ denotes a new parameter, separate from the centered remainder in the quotient partition. The quadratic becomes $de a^2+e(eV+r)a=nd^2V$. When the displayed bound fails, the search proves that $e^2a$ would lie strictly between $nd^2-1$ and $nd^2$.

### A family passing the preceding filters

Let $k=3n$ be the positive target and take $s=4k^3t^4$, $w=2k^2t^3$. For $K=k$ take $(U,V)=(2w^2+1,2w^2-1)$. For $K=-k$ take $(U,V)=(2w^2+2w+1,2w^2-2w+1)$. Both give the exact product $s^3-K=3nUV$.

For **all** $d>0$, $t\ge d^3$ with $d\mid U$, take $b=U/d$. Lean proves the old quotient and distance conditions, $3b\mid s^3-K$ and $0<s^3-K<3b^2(2b+2s)$. The second new inequality fails with $e=1$, excluding every positive integer root. The proof makes $d,t,b$ simultaneously arbitrarily large by taking $d=U(x)$ and $t=x+d^3$ for a sufficiently large $x$.

The limitation follows from a separate sufficient condition for passing both tests. If an integer $T>0$ has $B\le T^2$ and $3bBT\le s^3-K$, the inequalities hold even without a root. For the range above, $T=\lfloor s/64\rfloor$ works. No existence of an exact solution follows.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/root_trial.py --out "$run/roots"
lake env python3 -BS recheck.py "$run/roots"
```

## Can a partition depending on the solution cover every exact triple?

**Yes. All seven equations remain open in this trial.** Write the oriented equation as $x^3+y^3-u^3=K$ with $x,y\ge0$ and $K=\pm k$. Set $s=x+y-u$ and order $u-x,u-y$ as $a\le b$. The [existing reduction](../../Product.lean) gives $0<a\le b$ and

$$s^3-K=3ab(a+b+2s).$$

The [search](exact_trial.py) supplies this polynomial and a verified lower bound $s\ge30$ to the [general engine](../../engine/exact_partition.py). It finds $s<3b$ and assigns **every** exact solution to a unique quotient and remainder

$$s=qb+r,\qquad q\in\{0,1,2,3\},\qquad -b\le2r<b,\qquad b\mid r^3-K,\qquad b\le |r^3-K|.$$

For fixed $r$ the divisor list is finite. Substituting $s$ leaves a quadratic in $a$. Checking both roots rules out **every** $|r|\le32$ for both signs of all seven targets, with no bound on the bases. Equivalently, $|s-jb|>32$ for every integer $j$. For comparison, the represented level $K=-651$ has $(s,b,a)=(69,65,8)$ with $r=4$ and $(1995,986,491)$ with $r=23$.

The [pilot proof](ExactTrial.lean) also shows why increasing the radius alone cannot finish. For any positive $k$ and any finite radius $R$, take $v=|R|+k+10$, $b=v^3+k$ and $s=b-v$. These pairs pass the quotient, divisor, size and distance tests with $q=1,r=-v$. They even satisfy $0<s^3-k<3b^2(2b+2s)$. The missing step is to decide whether an **integer** $1\le a\le b$ satisfies the quadratic for any remaining pair. These examples make no assertion about that equality.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/exact_trial.py --out "$run/exact"
lake env python3 -BS recheck.py "$run/exact"
```

## Can finitely many quadratic families cover the candidates?

**Every finite collection leaves gaps, even after imposing any finite list of congruences.** The [pilot theorem](Coverage.lean) covers all seven targets and the represented control 282. For any bound $B$, it gives integers $B<x<y<z$, with $z-y>B$ and $4(z-y)\le x$, satisfying

$$x^3+y^3+(-z)^3\equiv k\pmod m$$

simultaneously for all the requested positive moduli. All three absolute coordinates avoid every listed sequence $aj^2+bj+c$ with natural coefficients, $a>0$, $j\ge0$. Constants are allowed too. This includes every finite list of $Z_j=Z+12Dtj+48D^3j^2$ with positive $D$ and natural $Z,t$, even if the pair sums differ between sequences. It also covers permutations since all three magnitudes avoid the list.

The [general coverage lemma](../../lean/FamilyCover.lean) produces a long interval free of those sequences. The pilot chooses three representatives of the required residues in separate portions of that interval. This rules out exhausting the modular candidates by this method. The witnesses need not solve the equation or meet additional non-modular restrictions. A proof covering just the exact solutions could still succeed.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/coverage_trial.py --out "$run/coverage"
lake env python3 -BS recheck.py "$run/coverage"
```

## What must every solution satisfy?

**At least one of the three pairs must give two coprime nonunit factors.** This holds separately for every target in the pilot. For a suitable cyclic ordering $(x,y,z)$ write $x=gu$, $y=gv$ with $g>0$ and $\gcd(u,v)=1$. Then

$$k-z^3=g^3LQ,\qquad L=u+v,\qquad Q=u^2-uv+v^2,$$

with $|L|>1$, $Q>1$ and $\gcd(L,Q)=1$. Every prime power dividing the normalized product $LQ$ divides one factor in full. Lean also rules out $|LQ|=p^e$ and $|k-z^3|=p^e$ for every prime $p$ and every $e\ge0$. Consequently the three absolute pair sums of cubes cannot all be prime powers. Which pair works can depend on the solution.

The [pilot proof](Primitive.lean) supplies the choice of pairs. Modulo 9, all three bases must have the same nonzero residue modulo 3. Two have the same sign. When they are unequal, their normalized sum has absolute value at least two and $4Q=L^2+3(u-v)^2$ gives $Q>1$. If they are equal, switch to a pair containing the third base. Its gcd must be one since its cube divides $k$. The [generator](primitive.py) rules out three exceptional equations for every target. For 114, $3a^3=114$ fails modulo 4, while $2a^3+(1-a)^3=114$ and $2a^3+(-1-a)^3=114$ fail modulo 5 and 7 respectively.

The [general search](../../engine/exhaustive.py) finds $Q=(u+v)(u-2v)+3v^2$. A common prime divisor of $L,Q$ must divide 3 or both $u,v$. Both options are impossible. The [general proof](../../lean/CoprimeCases.lean) works with any remainder $Cv^n$ whose coefficient is coprime to the linear factor. The remaining gap is to exclude the proper factorizations or reconstruct a solution. The control $(-5,4,7)$ for 282 already satisfies the condition, since $4^3+7^3=11\cdot37$.

## Unbounded square exclusions

**All seven targets remain UNKNOWN.** For each target the [pilot](SquareFamilies.lean) certifies two families of coprime splits. In both, the divisor, cofactor and third coordinate can simultaneously exceed any prescribed bound. One family violates the original near-square inequality. The other passes it for every choice of square factor and comparison point. **The power-gap proof excludes exact equality in both families.**

Write $K=k$ or $K=-k$ and $Z^3+K=DQ$, with $D,Q>1$. The constructions give $Q>D^2$, $\gcd(D,Q)=1$, and $p\equiv1\bmod 3$ for every prime $p\mid Q$. One integer $w$ witnesses

$$4Q-D^2\equiv 3w^2\pmod{3M},\qquad M=\operatorname{lcm}(1,\ldots,256).$$

Thus $(4Q-D^2)/3$ passes every square test through modulus 256. To recover an integer pair we need equality for some integer, which might differ from the modular witness. The two constructions do not exhaust the possible factorizations. The solvable control $282=(-5)^3+4^3+7^3$ also has both families.

### How the inequality works

The [general lemma](../../lean/NearSquare.lean) starts from $aY^2=X^3+c$ with $a>0$. For any integer $t\ge4$, put $r=X-at^2$ and $P=t(2at^2+3r)$. Then

$$a((2Y)^2-P^2)=r^2(3at^2+4r)+4c.$$

If $4|c|<at^2$ and $4r^2<at$, the right side is too small to reach the next distinct square after scaling. Lean proves $r=c=0$ in this case.

Given an exact split $D(D^2+3w^2)=4(Z^3+K)$, write $D=dv^2$ in **any** way. The substitution uses $a=3$, $X=4dZ$, $Y=4d^2vw$ and $c=16d^3(4K-D^3)$. For these targets $4K$ cannot be a cube modulo 9. Hence whenever $4|c|<3t^2$, we must have

$$3t\le 4(4dZ-3t^2)^2.$$

Removing $v^2$ lowers the height threshold by $v^6$. The inequality is automatic for $D>8|K|$ and $Z\le D^3$, even with this refinement.

### Why there are two families

The [search](square_families.py) starts with $h=u^3+K$ and $4h(Z+2u)=3S^2+9u^4$. This gives the identity

$$4(Z+2u)(Z^3+K)=(2Z^2+2uZ-u^2)^2+3S^2.$$

A coprimality certificate removes the exceptional primes. The [lifting lemma](../../lean/LiftDigits.lean) lets the search prescribe divisibility of $Z^3+K$ by arbitrarily large odd powers $D$ of $h$, leaving the quotient coprime to $D$. It also controls where the next parameter lies. Taking that parameter sufficiently large forces a square gap. Taking it in a shorter interval gives $Z\le D^3$, which proves the limitation above. Lean checks both constructions against the following stronger exclusion.

### Excluding the entire constructed range

The pilot supplies the parametrization. Write $D=h v^2$, $r=9u^4-8hu$, $S=B+hJ$ and $4hZ=3S^2+r$. For a certified starting value $B$ the proof covers **every** integer $v$ and $J\ge4D$, including indices never used by the lifting procedure. An exact square would give

$$3Y^2=(3S^2+r)^3+16h^3(4K-D^3),\qquad Y=4h^2vw.$$

The [general search](../../engine/power_gap.py) receives the expanded polynomial in $J-4D$, $v^2$ and $Y$. It searches for a translation and a rational polynomial near the required root. Here it finds $3S^3+3rS/2$. Once denominators are cleared the two neighboring squares lie strictly outside the possible range. The center is impossible because the gcd of the nonconstant coefficients of the difference does not divide its constant. Lean checks the translation, inequalities, divisibility and the substitution back into both constructions.

For $K=114$ the certificate has $h=457$, $r=-3983$ and $B=7487318$. It says nothing about a split that admits no such parameters. The missing step is a proof covering every admissible split or a different argument that avoids the restriction.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/square_families.py --out "$run/families"
lake env python3 -BS recheck.py "$run/families"
```

## Which factorizations can be eliminated?

**Every solution would have $|x|, |y|, |z|>1000$.** For each of the seven targets, the [interval proof](CubeRange.lean) covers every $z$ from $-1000$ through $1000$ and all integers $x,y$. Symmetry gives the claim for each coordinate. This interval was chosen to test the proof pipeline. It sets no search record.

**For arbitrary coordinates**, the [allocation rule](../../lean/ForcedPrimes.lean) strengthens the cyclic cover above. Every positive divisor of $Q$ is $1\bmod 3$. In particular, every full prime power in $LQ$ with prime $2\bmod 3$ must go into $L$. A prime $p$ outside the allowed class makes cubing injective modulo $p$. If $p$ divided $Q$, then $u^3\equiv(-v)^3\pmod p$ would give $p\mid u+v$, contradicting coprimality. The proof works for every odd prime degree.

The exact test uses $N=|k-z^3|$, $d=|x+y|$ and $w=|x-y|$. Even when $x,y$ share a factor,

$$d\mid N,\quad d\equiv N\pmod6,\quad 4N=d(d^2+3w^2).$$

For $N>0$, the last identity gives $0<d^3\le4N$. The [general checker](../../lean/DivisorRange.lean) verifies that the proposed range reaches every possible divisor and checks the only possible nonnegative square root at each one. The pilot also proves the residue filters modulo 7 and 9 before using them to skip coordinates.

The [automatic search](../../engine/forced.py) uses a related argument on [14 selected cases](../../benchmarks/forced.json), two per target. Each residual passes the binary equation modulo every integer from 2 through 256 and admits a coprime split obeying the prime restriction. For example, $114-(-94)^3=22\cdot37759$. The factors 2 and 11 force $22\mid d$. Of the six positive multiples within the bound, only 22 divides $N$. It requires $w^2=50184$, strictly between $224^2$ and $225^2$. The same search proves $x^5+y^5\ne1208$ and $x^7+y^7\ne-1234$. The three solvable controls remain UNKNOWN.

**There are also arbitrarily large excluded coordinates.** The [family proof](../../lean/FactorWindow.lean) takes $r=10p$ with a sufficiently large prime $p\equiv2\pmod3$. It chooses a root $z^3\equiv k\pmod r$ with $2|z|\le r$. Since $k$ is not a cube, $|z|$ grows without bound as $p$ grows. Then $r\mid d$ but $r^3>4N$. The residual still admits a coprime split $N=ab$ with $a,b>1$ and $a^2\le b$. That split need not pass the stronger prime or residue tests. This argument proves that for every bound there is an excluded coordinate beyond it. Other coordinates remain open, even after imposing all the necessary conditions.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/primitive.py --out "$run/allocations"
lake env python3 -BS pilots/three_cubes/windows.py --out "$run/windows"
lake env python3 -BS pilots/three_cubes/windows.py --interval 1000 --out "$run/interval"
lake env python3 -BS theorems.py --cases benchmarks/forced.json --out "$run/proofs"
for part in allocations windows interval proofs
do
  lake env python3 -BS recheck.py "$run/$part"
done
```

### Why zero surviving planes is insufficient

For 114, 390 and 732, Lean proves that requiring every solution to have an exact direction in a tested plane is equivalent to ruling out every solution. The [coverage rule](../../lean/Exhaustive.lean) gives this equivalence for any family whose members are already excluded. The same 49 planes are excluded for **282**, yet $(-5)^3+4^3+7^3=282$. This disproves the general inference from no moves to no solutions.

The [projection search](../../engine/patterns.py) also selects and intersects two independently necessary conditions. For 114 the result is nine cases. Exactly one coordinate is even, and exactly one is divisible by seven. The two positions can coincide. The seven targets give 75 cases in total, with nine each for 114, 390 and 732 and twelve each for the others. In every case the [checker](../../lean/Patterns.lean) verifies a modular witness that blocks all 49 maps computed from the point. Each witness fails the exact equation. This test leaves each case open.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/partitions.py --out "$run/partitions"
lake env python3 -BS pilots/three_cubes/primitive.py --out "$run/primitive"
lake env python3 -BS recheck.py "$run/partitions"
lake env python3 -BS recheck.py "$run/primitive"
```

## Which tangent moves survive?

**No guaranteed integral descent was found.** For 114, 390 and 732 none of the 49 tested normals permits an exact move at any integer solution. This rules out a method of moving between solutions. It leaves the original equations open.

The earlier [modulo-three restriction](#integral-tangent-moves) excluded 33 of the 49 primitive normals with coordinates of absolute value at most two, up to sign. This run tested the remaining 16. The following counts are per target. The last column lists representatives up to permutation and overall sign.

| Target | Further exclusions | Left | Remaining normals |
|---:|---:|---:|---|
| 114 | 16 | 0 | None |
| 390 | 16 | 0 | None |
| 627 | 7 | 9 | $(0,1,-1)$, $(0,1,2)$ |
| 633 | 10 | 6 | $(0,1,-1)$, $(1,1,-2)$ |
| 732 | 16 | 0 | None |
| 921 | 6 | 10 | $(0,1,-1)$, $(0,1,2)$, $(1,1,1)$ |
| 975 | 15 | 1 | $(1,1,1)$ |

For 975 the sole remaining normal requires the move to preserve $x+y+z$. No entry in the last column asserts that the move is possible. The [Lean theorem](../../lean/TangentCover.lean) quantifies over every solution and every exact tangent direction perpendicular to a tested normal. Only the normals are bounded. The proof also covers directions chosen from the solution itself.

### Turning exact division into a finite test

For a weighted diagonal cubic $F(X)=k$ and tangent vector $v=(a,b,c)$, let $D=F(v)$. The exact coordinate divisions imply

$$D\mid 3kabc.$$

The identity follows by expanding the two polar forms in the [tangent formula](#integral-tangent-moves). Removing any common factor from the direction preserves exactness. On the seven levels, a primitive direction satisfies $v=eX+3w$ for $e=\pm1$. Expanding the cubic and using tangency then yields $D\equiv -2e k\pmod{27}$.

The [search](../../engine/tangent_cover.py) groups normals by symmetry for the unweighted sum. Where a unit coefficient permits, it writes the direction as $(u,v,ru+sv)$. If the denominator and the product $J=uv(ru+sv)$ share a linear factor, it tries the remaining positive definite quadratic. Otherwise it tries the full denominator. Call the candidate factor $Q$. Exact rational elimination on the Sylvester matrix seeks an identity

$$C(au+bv)^n=Q U+J V.$$

Here $a,b$ are arbitrary integer coefficients. Primitivity lets us choose $au+bv=1$, so $Q\mid 3kC$. Lean checks the identity, both signs of every divisor, and every modular or size exclusion. When a factorization is singular the search can still exclude an entire plane by congruences. A surviving divisor or an incomplete search supplies no exclusion.

For example, normal $(0,1,-1)$ gives $D=u^3+2v^3$ and $C=2$. At 114, $D\mid684$ and $D\equiv\pm12\pmod{27}$ leave only $|D|=12$ or $228$. The local test modulo four forces $D$ odd, eliminating both. This argument uses no bound on $X$.

The engine also checked that it retained actual descents. At 867, $(-11,1,13)$ moves to $(10,-5,-2)$ while preserving the sum. At 750, $(-5,-5,10)$ moves to $(7,7,4)$. At 190, $(6,-3,1)$ moves to $(4,5,1)$. The [regression tests](../../test_tangent_cover.py) supply starting points and check the returned images.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/cover.py --out "$run/cover"
lake env python3 -BS recheck.py "$run/cover"
```

The [pilot](cover.py) exports the search decisions to `inputs.json`, the verified lists to `audit.json` and all seven open parent claims to `obligations.json`. The lists are upper bounds. The kernel checks the exclusions, while unclosed search traces are diagnostic only.

## Integral tangent moves

**For each of the seven, every integral tangent move with nonzero denominator changes each coordinate by $k$ modulo nine.** No such move can keep even one coordinate fixed. This restriction applies to arbitrarily large points and directions, including directions chosen from the point. It gives no proof that an integer solution exists or that every solution has a decreasing move.

For a weighted diagonal cubic $F(X)=\sum a_i X_i^3$ define $P(X,v)=\sum a_i X_i^2 v_i$. A tangent direction satisfies $P(X,v)=0$. With $D=F(v)\ne0$ and $N=3P(v,X)$, the remaining intersection is

$$Y_i=X_i-\frac{N v_i}{D}.$$

The [search](../../engine/tangent.py) tests divisibility separately in each coordinate. It can accept a fractional line parameter when the displacement is integral. It tries $v=(a_i X_i^2)_i\times h$ for primitive integer normals $h$ up to sign. It accepts a step only if the equation is preserved and $\max |Y_i|<\max |X_i|$.

The [Lean proof](../../lean/Tangent.lean) checks a finite residue condition for the supplied weights and target. For the seven targets, exact division forces $v_1\equiv v_2\equiv v_3\pmod 3$. Removing common factors of three preserves the image, so take these residues nonzero. Then $v\equiv\pm X\pmod 3$ with a common sign. Expanding $P(v\mp X,X)$ and using tangency yields $P(v,X)\equiv-k\pmod 9$. Also $D\equiv3v_i\pmod 9$. Because $3\mid k$, the identity $D(Y_i-X_i)=-N v_i$ gives $D(Y_i-X_i-k)\equiv0\pmod{27}$. Exactly one factor of three divides $D$, which proves the displacement restriction.

Every integer normal perpendicular to the direction must satisfy $3\mid h_1+h_2+h_3$. Of the 49 normals with each coordinate of absolute value at most two, 33 fail this necessary condition. Passing it gives no assurance of an exact move.

For each target the search also combined local witnesses into a single residue triple satisfying $F(X)\equiv k\pmod m$ where **all 49** directions fail at least one congruence $D t_i\equiv Nv_i\pmod m$. These triples obstruct deriving divisibility from the indicated congruence alone. They might never lift to integer solutions. The pilot records each modulus and triple in `inputs.json` and keeps the seven parent problems separate in `obligations.json`.

| Weights | Target | Starting point | Certified smaller point |
|---|---:|---|---|
| $(1,1,1)$ | 27480 | $(34,7,-23)$ | $(28,19,-11)$ |
| $(1,1,1)$ | 190 | $(6,-3,1)$ | $(4,5,1)$ |
| $(1,2,-3)$ | 66 | $(2,5,4)$ | $(4,1,0)$ |

The [pilot](tangents.py) supplies the starting points. The engine selects the directions and computes the images. These individual steps do not imply a descent for every point.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/tangents.py --out "$run/tangents"
lake env python3 -BS recheck.py "$run/tangents"
```

## Global descent

**All seven targets remain open.** Two different requirements fail. One method produces integers without returning to the same equation. Another returns to the same cubic at a smaller size but produces fractions.

### Integral substitutions

The [general search](../../engine/dilation.py) found one forced substitution modulo three in the original equation and two successive substitutions in the equivalent product equation for each target. None of the chains closed. These counts describe the search trace.

The [affine theorem](../../lean/AffineCubic.lean) covers a larger class than the search. Write $F(x)=\sum_i x_i^3$ in any finite dimension. Suppose $k$ and $s$ are nonzero rationals and a rational affine map satisfies

$$ F(Ax+b)-k=s(F(x)-k) $$

for **every rational vector** $x$. Lean and Nanoda verified that $b=0$, $s=1$ and $A$ permutes the coordinates. In particular this preserves the sum of squares. A composition of affine substitutions returning the polynomial up to a nonzero factor also falls under this theorem. The proof uses second differences to force distinct matrix columns to have disjoint support. The hypothesis leaves open identities valid only on a restricted set of solutions.

### Rational secants

The [secant search](../../engine/secant.py) finds rational points $P=p/d$ on a weighted diagonal cubic. The [pilot](SecantTrial.lean) supplies all three weights equal to one and proves the height floor $B=205$ using the [existing bound on the total](../../Product.lean). If a solution had every coordinate below 205 in absolute value, a total above 204 in absolute value would force the absolute value of the sum of cubes to exceed 1,000.

| Target | Numerators $p$ | $d$ |
|---:|---|---:|
| 114 | 27, 14, 13 | 6 |
| 390 | 749, 312, 97 | 105 |
| 627 | 79, 74, 57 | 12 |
| 633 | 275, 182, 68 | 35 |
| 732 | 383, 341, 236 | 53 |
| 921 | 602, 216, 127 | 63 |
| 975 | 435, 359, 91 | 51 |

For a hypothetical integer solution $X$ define

$$R=\sum_i p_i X_i^2-dk,\qquad L=\sum_i p_i^2 X_i-d^2k,\qquad D=dR-L.$$

The third intersection along the line through $P$ and $X$ is $Y=(Rp-LX)/D$, counting multiplicities. Set $m=\min_i p_i$, $V=\sum_i p_i^2$ and $G=dB-\max_i |p_i|$. The [Lean rule](../../lean/Secant.lean) requires $m,G,d>0$ and

$$2B(VB+d^2 k)<G(mB^2-dk).$$

Every row satisfies this condition. The search caps denominators at 160 and absolute numerators at 1,024. **The theorem has no such search bounds.** For every rational point meeting the test and every integer solution, $D>0$, $F(Y)=k$ and $\max_i|Y_i|<205$. Since the box contains no integer solution, at least one numerator fails divisibility by $D$. This excludes the tested secant method as an integer descent. It says nothing about whether an original integer solution exists.

### Replay the descent tests

From the repository root with the pinned toolchain, run the [two-formulation search](../../benchmarks/README.md#integral-descent-by-substitution) and then verify the two limitations.

```sh
run=$(mktemp -d)
lake env python3 -BS pilots/three_cubes/secants.py --out "$run/limits"
lake env python3 -BS recheck.py "$run/limits"
```

The eight theorems in `audit.json` cover seven secant results and one general affine result. `obligations.json` separately records the seven open parent claims.

## Global cofactor test

**All seven cases remain UNKNOWN.** [Lean and Nanoda checked 14 theorems](height/audit.json), one necessary condition and one limitation per target. The argument has no upper bound on the signed integer bases.

Write $S=x+y+z$, $s=|S|$ and $N=|(x+y)(y+z)(z+x)|=|S^3-k|/3$. For **every** prime power dividing $N$, let $m$ be the positive integer left after removing it. In addition to the earlier $s<51m^2$, every solution must satisfy

$$s^3\le C_k m^4.$$

Thus the lower bound on $m$ grows as $s^{3/4}$, up from $s^{1/2}$. The table gives one example per target passing the earlier cofactor inequality and failing this one. The [arithmetic test](../../test_heights.py) checks that $N/m$ is prime in each example. Other tests may also reject these totals.

| Target | $C_k$ | Example $S$ | $m$ |
|---:|---:|---:|---:|
| 114 | 411264 | −1926 | 10 |
| 390 | 463104 | −1740 | 10 |
| 627 | 507456 | −1629 | 8 |
| 633 | 507456 | −1407 | 8 |
| 732 | 523584 | −5172 | 20 |
| 921 | 546624 | 2451 | 10 |
| 975 | 561600 | −1689 | 8 |

### How the bound was found

The [general search](../../engine/heights.py) divides a polynomial by a power of a variable linear form and clears denominators. For a supported sparse remainder, it checks possible zeros and searches integer weights from 1 to 32 for a bound on a sum of squares. The [Lean rule](../../lean/Height.lean) checks the identity, the exceptional values and the inequalities. The [pilot](global_bound.py) supplies the polynomial, sign choices and previously proved estimates. The search works within these templates.

Here the [reduction](../../Product.lean) gives $N=abc$, $s\ge205$ and $3N=s^3-K$ with $K=\pm k$. The three positive factors have a largest member exceeding the other two combined by $2s$. Order the contributions of a chosen prime power by divisibility and call the middle contribution $t$. If $s>2m$, then $a\le2m$, $ab\le 2mt$, $t\mid 2s+a$ and $t^2\mid N$. The search found

$$12N-(2s+a)^2(s-a)=3sa^2+a^3-4K.$$

The right side is nonzero and has absolute value at most $Hsa^2$ for the computed $H$. Since $t^2$ divides it, this bounds $b^2$ by $4Hm^2s$. Combining $c\le b+3s$ with the earlier cofactor bound controls $c^2$ by a constant times $sm^2$. Finally $s^3\le4abc$ and $t\le3s$ give $s^2\le24mc$. Squaring and cancelling $s$ gives the result. The case $s\le2m$ follows directly.

### Why these tests still leave a gap

For **every finite list of positive moduli**, [the second theorem](Survivors.lean) gives arbitrarily large positive totals $S=3T$ passing both earlier congruences with a common witness and satisfying $S^3\le m^4$ for every prime power removed from the required value $9T^3-k/3$. This is stronger than the new cofactor test. The product of the witness factors only agrees with that required value modulo the chosen moduli. No exact representation follows.

The [construction](../../lean/Survival.lean) takes $R$ equal to three times the product of the moduli. It multiplies a sufficiently large admissible total by $1+27R^3k^2$ to obtain $w$, then sets $S=w+R(w^3-k)$. Both steps preserve the required residues. The factors $w^3-k$ and $1+R(S^2+Sw+w^2)$ of $S^3-k$ are coprime. Removing any one prime power leaves at least the smaller factor before dividing by three. This argument concerns the tests above. It leaves the exact additive constraint on the factors unresolved.

Replay the saved export or rebuild it from the repository root.

```sh
python3 -BS recheck.py pilots/three_cubes/height
python3 -BS pilots/three_cubes/global_bound.py --out replay_global
```

## Updated search

The [new regression test](../../test_discovery.py) runs the original controls and auxiliary statements again. Adynatos now finds modulus 9 for 4 and 5, leaves the three representable controls UNKNOWN, and proves all six auxiliary statements, including the missing power-divisibility argument. The original evidence below is preserved as the baseline.

## Original search

The unchanged 15,627-theorem engine ran with its default limit of three rounds. The inputs place no size bound on the integer variables.

| Test | Result |
|---|---|
| [Original equations](original/audit.json) | 7 UNKNOWN |
| [Equivalent product equations](exact/audit.json) | 7 UNKNOWN |
| [Direct controls](controls/audit.json) | 5 UNKNOWN, including two known impossibilities |
| [Auxiliary theorem search](links/audit.json) | 5 proofs from 6 requests |
| [Combined verification](verified/Claims.lean) | 7 simultaneous modular results and 5 control results |

The direct tactic missed the familiar modulo 9 obstruction for 4 and 5. A separate Lean argument ruled out both. Explicit integer triples established that 3, 6 and 42 are representable. This distinction matters because a search failure alone gives no evidence about the truth of the claim. Lean and Nanoda verified the auxiliary proofs and the combined results. They did not certify any UNKNOWN verdict as a theorem.

## Why the modular result holds

For each target write $k=3n$. Given a solution, its sum $S=x+y+z$ is divisible by 3 since each integer cube equals its base modulo 3. With $t=S/3$, $a=x-S$ and $b=y-S$, define

$$F(t,a,b)=9t^3-ab(a+b+6t).$$

Then $x=3t+a$, $y=3t+b$, $z=-(3t+a+b)$ and the sum of their cubes is exactly $3F$. Thus the integer equation is equivalent to $F=n$. The order of the first two bases does not affect the identity.

The [witness search](find.py) found two rational points for each target, with relatively prime denominators. Each row of [points.json](points.json) contains $[d,x,y,z,t,a,b]$, where the numerators satisfy $x^3+y^3+z^3=kd^3$ and $F(t,a,b)=nd^3$.

| Target | Denominators |
|---:|:---|
| 114 | 3 and 22 |
| 390 | 4 and 21 |
| 627 | 2 and 3 |
| 633 | 3 and 4 |
| 732 | 3 and 10 |
| 921 | 3 and 5 |
| 975 | 3 and 4 |

For example, the two representations of 114 have numerators $(19,-36,35)$ and $(56,-139,155)$. For any prime power, at least one of the two denominators is invertible. Use that point for the prime power, then combine the coordinates by the Chinese remainder theorem. Applying the construction to the product of the requested moduli gives one common witness. The proof permits arbitrarily large positive representatives $L<t<a<b$, preserving the exact additive relation between the bases and satisfying both equations modulo every requested modulus.

[LocalForms.lean](verified/LocalForms.lean) contains the general argument for homogeneous ternary forms that preserve congruences. [CubesTrial.lean](verified/CubesTrial.lean) applies it here. The proof uses an explicit decomposition of the modulus. Adynatos found and chained the [five intermediate proofs](verified/Links.lean) used for coprimality and transferring congruences. The final [audit](verified/audit.json) covers 3,475 declarations.

The conclusion concerns checking these equations modulo fixed integers. It leaves open global arguments, including those that choose a divisor based on a hypothetical solution or use additional integer constraints.

## Reproduce

[demo.json](demo.json) gives one triple per target that passes every modulus from 2 through 1,000, with every base larger than $10^{17}$ in absolute value. None satisfies the exact equation. Regenerate the examples with Python 3.10 or later using `python3 -BS witness.py`.

The included engine uses Lean 4.37.0, mathlib pinned in [lakefile.toml](../../lakefile.toml), leanexport 3.1.0 and nanoda_bin 0.4.31. Use the binaries on PATH and mathlib on LEAN_PATH, or the project’s local toolchain configuration. From this directory run

```sh
python3 -BS ../../recheck.py links
python3 -BS ../../recheck.py verified
python3 -BS certify.py ../.. rebuilt
python3 -BS ../../theorems.py --cases original/inputs.json --out new_original
python3 -BS ../../theorems.py --cases exact/inputs.json --out new_exact
python3 -BS ../../theorems.py --cases controls/inputs.json --out new_controls
python3 -BS ../../theorems.py --cases links/inputs.json --out new_links
```

The searches use trusted Lean source. The build commands require fresh output directories. The two replay commands use saved proof exports and Nanoda without rerunning the searches.
