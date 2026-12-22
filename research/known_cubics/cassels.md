# A second use of the prime-pair argument

[Cassels and Guy](arguments.md#cassels-and-guy) proved the projective surface has no rational point. Here the [assisted replay](surface_global.py) verifies the signed-integer benchmark directly. The root Check.casselsGuy has no extra hypotheses. The proof uses the [same norm transfer](../../lean/PairedNorm.lean) as the [prime-parameter cases](compatibility.md), with a new rule for joint cancellation on principal ideals.

## Projections

Suppose $5x^3+9y^3+10z^3=12$. Reduction modulo 9 gives $x\equiv z\equiv2\bmod3$. Modulo 5 gives $y=2+5h$. Also $y$ is odd, since otherwise $x^3+2z^3\equiv4\bmod8$, which is impossible by parity and the residues of even cubes.

Take $a^3=2$, $c^3=3$, $b=ac$. In $K=\mathbb Q(a)$ and $L=\mathbb Q(b)$ respectively set

$$A=(x+az)/(1+a),\qquad B=(b^2-3y)/(27+15b+8b^2).$$

Their coefficient triples are $((x+2z)/3,(z-x)/3,(x-z)/3)$ and $(-4-3h,4+7h,-1-3h)$. The denominators have norms 3 and 45. Therefore the common norm is $(4-3y^3)/5$, nonzero and prime to 3. Use **$B$ first**. Its adjugate is primitive. Otherwise a common prime divisor would also divide every coefficient of the adjugate of $b^2-3y$, namely $(9y^2,6,3y)$. The only possibilities are 2 and 3. Odd $y$ excludes 2, and the norm excludes 3.

The [formal reduction](SurfaceReduction.lean) uses a shorter certificate. Write $h=1+2j$ and $x=z+3k$. Then $A=(z+k,-k,k)$. The adjugate $(r,s,t)$ of $B$ satisfies $-7r+3s+18t=2$ and $t=1+2(80j^2+121j+46)$. These identities express 1 as an integral linear combination of the coordinates. After the norm transfer the final contradiction uses only $h,z,k$ modulo 9.

## Characters discovered from small primes

[The search](../../engine/norm_characters.py) computes the unit group modulo cubes in each residue ring. For every scalar and every pair of norm-prime lifts through 31 it adds a linear equation over $\mathbb F_3$. The simultaneous kernel supplies candidate characters. A pair and its negative count once. The moduli here are 3 in $L$ and 9 in $K$.

One of the four candidates has the following form on triples $(r,s,t)$. In $L$ let $G=r(s-t)-s^2\bmod3$. In $K$ put $u=r-s+t$, $i=(s-2t)/u\bmod9$, $j=t/u\bmod3$, always using least nonnegative residues. Define

$$F=\lfloor i/3\rfloor + M_{i\bmod 3,j}\bmod3,\qquad
M=\begin{pmatrix}0&0&2\\2&1&2\\1&1&0\end{pmatrix}$$

with row and column indices starting at zero. The denominators are invertible on units. [characters.py](characters.py) checks the multiplication law on every pair of units of each finite ring, vanishing on scalars and recovery from the sampled equations. It checks all possible $x,z\bmod27$ and $h\bmod3$ satisfying the necessary congruence modulo 27. The pairs $(F(A),G(B))$ are $(0,2)$ and $(2,0)$. Either way the sum is 2. Thus it remains to show compatibility at every prime other than 3.

[A second discovery route](filtration.py) starts without any sampled primes. From two relative polynomial models and precision 9 the engine finds 17 necessary pairs of relative norms. Adding their equations to the character search reduces 104 candidate pairs to four, up to simultaneous sign. One pair matches the supplied formulas on all units. [CharacterLaws.lean](CharacterLaws.lean) verifies multiplication by reducing the first character to normalized coordinates and checking all $9^4$ inputs. [SurfaceUnits.lean](SurfaceUnits.lean) checks both characters on infinite unit groups by reducing along unit orbits.

## Units and prime ideals

$\mathcal O_K=\mathbb Z[a]$ as [before](compatibility.md). Also $\mathcal O_L=\mathbb Z[b]$, since the only primes dividing the polynomial discriminant $-972$ are 2 and 3, at both of which the polynomial is Eisenstein. Its Minkowski bound is below 9. Generators of the linear primes over $2,3,5,7$ are supplied by the [norm-p tables](../../engine/pure_order.py). Over 2 and 3 the primes are totally ramified. Over 5 the quadratic prime is the complement of the linear prime in $(5)$, and over 7 the polynomial splits. The [general criterion](../../lean/FullPrincipal.lean) only needs degree-one root lifts and a check for higher degrees below the bound. A prime with $p^2\le8$ must be 2, which divides 6. Every prime over it contains $b$. The quadratic prime over 5 has norm 25, beyond the cutoff. This proves class number one.

Both characters vanish on all global units. Here are bounds for reproducing this check. Change signs for norm $-1$. Use the [unit orbit argument](../../lean/PureRule.lean) with norm-one units $(5,4,3)$ in $K$ and $(109,60,33)$ in $L$, both of character zero. Their real values lie in $(1,27)$ and $(1,364)$ respectively. Multiplication by a suitable integral power places the real value of any norm-one unit in $[1/9,3)$ or $[1/52,7)$ respectively. If the real cube root is $t$ and the real value is $u$, the coefficients satisfy
$3(A^2+t^2B^2+t^4C^2)=u^2+2/u$.
The resulting coordinate bounds are $(2,2,2)$ and $(7,4,2)$. The script checks every norm-one triple in these boxes. Thus $F,G$ are well-defined on ideals prime to 3.

## The common field

Let $E=KL$ and $s=(1+a)/c$. Then $s^3=1+a+a^2$ is a unit. The polynomial for $\pi=s-1$ is $X^3+3X^2+3X-a-a^2$, Eisenstein at $1+a$. Hence $[E:K]=3$, there is just one prime above 3, and $\pi$ is a local uniformizer. The relative power basis gives a discriminant bound
$\sqrt{|D_E|}\le (108\cdot27)^{3/2}=157,464$.
The [Minkowski bound](https://math.mit.edu/classes/18.785/2021fa/LectureNotes14.pdf#page=7) is below 389. The ideal of $\pi$ has norm 6 since its relative norm is $a+a^2$. It replaces the sole prime above 3 in the generating set by one of degree one above 2. That prime projects to $(a)$ and $(2-b)$, whose respective characters are both zero.

The [field construction](SurfaceFields.lean) uses residue maps at 31 and 7 to establish the required degrees. [SurfaceGrid.lean](SurfaceGrid.lean) proves the size bound by replacing three columns in the basis $a^i c^j$ with $s,as,s^2$. Each replacement contributes a factor of three to the lattice index.

## Cancellation on the full integer ring

Take the ideal $(\pi,9)$ in $\mathcal O_E$. Its index divides $\gcd(6,9^9)=3$. A prime over 3 containing $\pi$ makes this ideal proper, so its index is exactly 3. This gives a complete set of digits in the full ring. No integral basis of the degree-nine field is required.

[LocalFiltration.lean](../../lean/LocalFiltration.lean) first discards the zero digit by norm coprimality. A nonzero digit can be multiplied by a scalar to make it one. At level $k$ a power of $1+\pi^k$ corrects the next digit. Since $9\mid\pi^{18}$, 17 corrections suffice. [NormPrecision.lean](../../lean/NormPrecision.lean) proves that reducing an integral input modulo an odd integer preserves its relative cubic norm modulo the same integer. Thus a final element congruent to one has character zero on both sides.

Both fields use the **same** $\pi$. Its second relation is $\pi^3=-3\pi^2+(b-3)\pi+b$, since $b(1+\pi)=a+a^2$. [ShiftNorm.lean](../../lean/ShiftNorm.lean) reconstructs each power and takes the determinant of multiplication by $1+\pi^k$ in both bases. At $k=2$ the characters are 1 and 2. Individual vanishing would reject this valid pair. [SurfaceLocal.lean](SurfaceLocal.lean) also checks that changing one sign fails and stopping at power 17 loses precision. [JointProjection.lean](../../lean/JointProjection.lean) passes the joint result to generators of the same principal ideal after squaring to handle unit ambiguity.

Finally the script checks all 72 required first roots, 42 second roots and 48 pairs through 388. At 2 both projections are totally ramified, so the two characters on projected prime ideals vanish in sum by the linear pair at 2. At every other prime away from 3 the [same residue-degree argument](compatibility.md#from-the-finite-check-to-all-root-pairs) applies. Thus the sum vanishes on the class generators, hence on every ideal prime to 3. Passing to each pair of linear primes proves compatibility for all primes dividing the common norm. Transfer gives $G(B)+F(A)=0$, contradicting the value 2 above.

## A prime where equal norms are insufficient

The repeated primes in range have $p^2\le388$ and $p\ne3$. At 7, $X^3-6$ splits and $X^3-2$ has no root. The elements $(13,-3,-2)$ for 6 and $(7,0,0)$ for 2 both have norm 343. Their character values are 2 and 0, so equal prime-power norms alone cannot justify cancellation.

[The residue-size rule](../../lean/FrobeniusClass.lean) uses the common field. If an element of norm $p^d$ lies in a given prime ideal, the norm of the ideal divides $p^d$. To rule out an exponent $i$ with $0<i<d$, exhibit a residue violating $y^{p^i}=y$. If all smaller exponents fail, the element generates the ideal.

[The application at 7](CasselsSeven.lean) multiplies the three elements $-5+b+b^2$, $7-2b-b^2$ and $1+b$. Their product is $7(1-6b+3b^2)$, so every prime over 7 contains at least one of them. Each has absolute norm 343 in the extension. The relation $a^3=2$ excludes residue fields of sizes 7 and 49. Thus each prime over 7 has trivial class. [SurfaceClass.lean](SurfaceClass.lean) applies this result in the constructed tower and uses the norm-two inverse class at 3. [SurfaceTransfer.lean](SurfaceTransfer.lean) then extends compatibility to every prime outside 3, with no bound on the signed coordinates.

For the Lean and Nanoda replay, follow the [benchmark commands](README.md). To reproduce the finite computations for both field pairs, run `python3 -BS research/known_cubics/characters.py` from the repository root.
