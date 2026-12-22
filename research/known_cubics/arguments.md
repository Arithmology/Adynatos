# What the nine missed cubics teach us

The nine missed [inputs](cases.json) fall into five groups. The benchmark labels and coefficient choices are ours. Each published result below is a reference for designing and testing proof rules. Only a certificate for the original Lean proposition counts towards the score.

[Yuri Manin’s 1968 paper](https://www.mathnet.ru/rus/im2514) studies how intersections with lines induce operations on classes of points of a cubic hypersurface. His [1969 sequel](https://www.mathnet.ru/rus/sm3583) connects this approach with Brauer equivalence. Both appeared in English. The transferable question for Adynatos is which operations respect the equivalence classes used by a reduction. In particular, scaling projective coordinates over a field can destroy integrality on an affine chart. The example at 71 below shows the cost of forgetting that condition.

## Three equal-coefficient equations

[Julian Lyczak, Vladimir Mitankin and H. Uppal, §6, pp. 22–23](https://arxiv.org/pdf/2311.10008#page=22) give a family with an integral Brauer–Manin obstruction. A global point would have to give local invariants summing to zero modulo one. In this family the contribution at 3 is fixed and the choices at 2 leave totals of one third or two thirds. Local points exist everywhere, but no choice has the required total.

Adynatos takes a different route here. Suppose that a solution gives integers $u,v$ and the norm $N=u^2-uv+v^2$. The search looks for an exact identity

$$NQ=c(r^3-2s^3)$$

where $c,r$ are nonzero constants and no prime congruent to 1 modulo 3 divides $cr$. It independently checks that the equation forces $3\\nmid N$, $3\\mid v$ and $2\\nmid v$. In these three examples $u=x$, $v=x-y$, $Q=a(x+y)$, $c=b$, $r=1$ and $s=-z$. The quotient and the variables are discovered by polynomial division.

* For any prime $p\\mid N$ congruent to 1 modulo 3, the identity makes 2 a cube modulo $p$. Neither $r$ nor $s$ can vanish there. The prime support check matters. For $x^3+y^3=7+14z^3$ the triple $(-2,1,-1)$ has norm 7 and invalidates cancellation.
* [CubeSymbol.lean](../../lean/CubeSymbol.lean) proves the necessary direction of [Gauss's criterion](https://www.math.uni-hamburg.de/personen/charlton/teaching/primes_17/primes.pdf#page=73) via a Jacobi sum. In each nontrivial fiber of the cubic character of $t(1-t)$, the maps $t\\mapsto 1-t$ and $t\\mapsto 1/(1-t)$ give orbits of size two and three respectively. The resulting norm representation of $p$ has second coordinate divisible by six.
* [SplitNorm.lean](../../lean/SplitNorm.lean) divides out such a representation or its conjugate. For other primes dividing the norm both coordinates are divisible by the prime and can be reduced together. In either case the norm decreases, divisibility of the second coordinate by 3 persists and evenness propagates back to the original pair. At norm one the second coordinate must be zero. This contradicts the forced odd parity.

This argument uses a prime of a hypothetical solution, at arbitrary size. Checking more fixed moduli cannot supply that step. The search also permits a nonconstant polynomial quotient and a monomial $s$.

## Three equations with a prime parameter

[Lyczak, Mitankin and Uppal, Definition 8.1](https://arxiv.org/pdf/2311.10008v4#page=30) use a projective surface $X$. An integral point of $125x^3+5qy^3+4qz^3=2$ would give $[5x:-1:y:z]$ on $X$ since

$$(5x)^3+2(-1)^3+5qy^3+4qz^3=0.$$

This corrects the coordinate order of the map printed in [Proposition 8.11](https://arxiv.org/pdf/2311.10008v4#page=34). The first coordinate vanishes modulo 5 and the second is a unit. [Corollary 8.10](https://arxiv.org/pdf/2311.10008v4#page=33) claims that under these conditions the sum of local invariants for the specified class on $X$ is two thirds modulo one. That would exclude a global point by [reciprocity](https://math.mit.edu/~poonen/papers/insufficiency.pdf#page=3).

**The projective claim fails as stated in v4.** Take $q=71$, a prime congruent to 8 modulo 9. The point $[5:-3:-1:1]$ satisfies both conditions at 5 and

$$125-54-355+284=0.$$

The final coordinate is 1, so this gives an integral projective point at every finite place. As a rational point it has zero sum by reciprocity. [validate.py](validate.py) checks the arithmetic and congruences in Lean. The use of reciprocity here is a mathematical argument outside that check.

Recovering the affine chart with second coordinate $-1$ requires division by 3. This gives $(1/3,-1/3,1/3)$ and leaves the integer question undecided. The example challenges the uniform justification for Proposition 8.11. It supplies neither an integer solution for 71 nor a counterexample to the individual conclusions for 17 or 53. The [independent ideal-class argument](compatibility.md) proves the integer exclusions at 17 and 53 in Lean without invoking the disputed projective claim. At 71 an argument using this chart must preserve the constraint on the second coordinate.

### A direct test of the affine claim at 71

There is a stronger check that does not use any of the disputed local symbol calculations. **Assuming [Proposition 8.3](https://arxiv.org/pdf/2311.10008v4#page=31), the integral Brauer–Manin set in [Proposition 8.11](https://arxiv.org/pdf/2311.10008v4#page=34) is nonempty at 71.** This conditional conclusion concerns the proposed obstruction. Existence of an integer solution remains unresolved here.

1. With $(\ell,p,q)=(2,5,71)$ the three primes are respectively 2, 5 and 8 modulo 9. On the generic fibre, $(x,y,z)\mapsto[5x:-1:y:z]$ is an isomorphism to the open set with second projective coordinate nonzero. Its inverse normalizes that coordinate to $-1$ and divides the first by 5. We need an isomorphism over $\mathbb Q$ only.
2. Keep the rational point $P=(1,-1,1)/3$ at the real place and at every finite prime except 3. It is integral at all those finite primes, including 5.
3. At 3 take $(u/5,-1,1)$ for $u\in\mathbb Z_3$ satisfying $u^3=73$. Its left side is $73-355+284=2$. To construct $u$, put $u=1+3t$. Then $u^3-73=9(3t^3+3t^2+t-8)$. At $t=-1$ the parenthesis is $-9$ and its derivative is 4. Hensel's lemma gives the required root.
4. Proposition 8.3 states that the Brauer group modulo constants is generated by a class whose evaluation is constant at every place other than $p=5$. In particular the value at 3 is unchanged. The same holds for any multiple plus a constant class. Transporting along the generic isomorphism, **every** class on the affine generic fibre therefore pairs with this family exactly as with the diagonal rational point. By [reciprocity](https://math.mit.edu/~poonen/papers/insufficiency.pdf#page=3) that pairing is zero.

[LocalPatch.lean](../../lean/LocalPatch.lean) proves the general replacement and preservation lemmas. [IntegralPatch.lean](IntegralPatch.lean) verifies the point maps over characteristic-zero fields, the rational point, the 3-adic root, integrality at every prime and preservation for all evaluations satisfying the stated constancy condition. [The export](patch.py) counts zero cubic refutations. Brauer functoriality, the constancy premise and global reciprocity are external to these Lean proofs. No assumption about completeness of the Brauer–Manin obstruction is made.

### Where the invariant calculation breaks

The problem occurs before the choice of affine chart. In [§4.3, p. 18](https://arxiv.org/pdf/2311.10008v4#page=18), the automorphism $r$ fixes $\omega$ and sends $\beta$ to $\omega^2\beta$, where $\omega$ is a primitive cube root of unity. [Table 2, p. 19](https://arxiv.org/pdf/2311.10008v4#page=19) includes the factor $r(\varepsilon)/\varepsilon$ in the calculation at 3. [Lemma 8.7](https://arxiv.org/pdf/2311.10008v4#page=32) selects $\varepsilon\in\mathbb Q(\beta)$ of norm $-5q$. The proof of [Proposition 8.8, p. 33](https://arxiv.org/pdf/2311.10008v4#page=33) treats this $\varepsilon$ as fixed by $r$.

This is impossible for every prime $q$ in the family. Here $\beta^3=4/5$, so the three images of $\beta$ under $1,r,r^2$ are the roots of its irreducible cubic. Write $\varepsilon=x+y\beta+z\beta^2$ with rational coefficients. The three images of $\varepsilon$ then have sum $3x$ and product $-5q$. If $r$ fixed $\varepsilon$, the sum would give $\varepsilon=x$ and the product would give $x^3=-5q$. But the exponent of 5 in a rational cube is divisible by 3, while $5\nmid q$ gives exponent 1.

[OrbitNorm.lean](OrbitNorm.lean) checks this implication for any prime with exponent one in the orbit product. [The validation export](validate.py) specializes it to 5. This identifies an invalid reason for dropping the factor. A nonidentity factor can still give a zero Hilbert symbol. Determining that symbol requires a separate calculation. Only the projective example above directly contradicts the stated total at 71.

### Restoring the term at 3

Use the paper's [equations (4.5) and (4.6)](https://arxiv.org/pdf/2311.10008v4#page=17) with $\lambda=1-\omega$. We report symbol values in **thirds**, modulo 3. Since $-1$ is a cube and $-2\equiv1+\lambda^2\bmod\lambda^3$, the symbol $(1+c\lambda+O(\lambda^2),2)$ has value $-c$.

Choose the embedding with $\beta\in\mathbb Q_3$ as in Proposition 8.8. Put $b=2/\beta$, so $b^3=10$, $r(b)=\omega b$ and $b\equiv1\bmod3$. Take $\varepsilon=P(b)$ with $P(T)=-(5+2T+T^2)u(T)$ using the table below. The first factor has norm $-5$ and $u(b)$ has norm $q$. Thus each choice is integral of norm $-5q$ as required.

Because $3$ is a unit times $\lambda^2$ and $P(1)$ is a unit at 3, the missing factor is

$$\frac{P(\omega b)}{P(b)}\equiv 1-\lambda\,\frac{P'(1)}{P(1)}\pmod{\lambda^2}.$$

Its symbol contributes $D=P'(1)/P(1)\bmod3$. At the point used in the paper, $h=(1-\omega\beta)/(1-\beta)\equiv1+\lambda\bmod\lambda^2$ since $\beta\equiv2\bmod3$. Hence $(h,2)=2$ in thirds. Retaining the other terms in [Propositions 8.8–8.9](https://arxiv.org/pdf/2311.10008v4#page=33) gives $D-2$ at 3, $1$ at 5 and zero elsewhere.

| $q$ | $u(T)$ | $D$ in thirds | Total modulo one |
|---:|---|---:|---:|
| 17 | $3-T$ | 0 | $2/3$ |
| 53 | $-3+2T$ | 0 | $2/3$ |
| 71 | $-9+2T^2$ | 1 | $0$ |

This recovers the obstruction at 17 and 53 under the paper's other formulas. At 71 the corrected total agrees with the rational projective point. This class therefore gives no contradiction there. The [validation](validate.py) checks the finite norm, derivative and total arithmetic. The local-field formula, the other places and the passage to the integral obstruction remain mathematical arguments outside Lean.

### Independent checks of the domain

The following integer numerators and positive common denominators give rational solutions of all six affine equations. They can be checked by multiplying the equation through by the denominator cubed. In particular these cases cannot be excluded over the rationals. The row for $q=17$ also avoids reliance on the example in Remark 8.4, whose displayed projective tuple gives 4 on substitution into the homogeneous polynomial.

| Input | Numerators $(X,Y,Z)$ | Denominator |
|---|---|---:|
| equalA | $(-7,29,13)$ | 32 |
| equalB | $(-19,77,9)$ | 64 |
| equalC | $(-35,13,-49)$ | 34 |
| primeA | $(-3,-5,10)$ | 30 |
| primeB | $(3,-5,10)$ | 45 |
| primeC | $(1,-1,1)$ | 3 |

## Cassels and Guy

[Cassels’s own account, p. 195](https://www.numdam.org/article/RSMUP_1995__93__187_0.pdf#page=9) separates discovery from proof. His student Mike Guy screened cubic surfaces with coefficients up to 50 for local solubility and absence of small points. John Conway brought one candidate to Cassels, who proved it had no rational point. No search bound was a premise of that proof.

[J. W. S. Cassels and M. J. T. Guy (1966)](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-hasse-principle-for-cubic-surfaces/5F81607DFFB69A2E3BF4B29DA424D6D2) used ideal class group calculations. An affine solution would yield the rational point $[x:y:z:-1]$ on $5X^3+9Y^3+10Z^3+12T^3=0$. [Kresch and Tschinkel, §9, pp. 21–22](https://math.nyu.edu/~tschinke/papers/yuri/08br/br.pdf#page=21) give a later proof over a field containing a primitive cube root of unity. They cover the surface with charts carrying cyclic algebras and compute a total invariant of two thirds. Here it is sound to exclude a larger domain. A reusable rule needs both a proof that every input point maps into the larger domain and a proof that the charts cover every such image.

## Selmer

Ernst Selmer gave this example in 1951. [Keith Conrad's exposition, §3](https://kconrad.math.uconn.edu/blurbs/gradnumthy/selmerexample.pdf#page=2) follows Cassels. The substitution $(X,Y,Z)=(2y,x,-z)$ gives $X^3+6Y^3=10Z^3$. Factor $X+Y\\alpha$ in the cubic ring with $\\alpha^3=6$. On a primitive solution the exceptional ideals over 2 and 5 can be isolated, and the remaining ideal is a cube. Class number one permits passage back to elements. Units modulo cubes must still be accounted for. After this step the missing $\\alpha^2$ coefficient forces three new integer coordinates to be divisible by 3, successively modulo 3, 9 and 27. Division by 3 gives an infinite descent.

Adynatos proves that every solution has a lift using an explicit descent. Write $A=X+Y\alpha$ with $\alpha^3=d$ and $N(A)=m Z^3$. For Selmer the search finds $(X,Y,Z)=(4y,2x,-2z)$, $d=6$, $m=10$. Common factors can be removed until $Y,Z$ are coprime. In that case $3\nmid Z$.

1. [PureLift.lean](../../lean/PureLift.lean) uses two linear congruences modulo $Z$ and the pigeonhole principle to find $B\ne 0$ with $AB=ZD$ and $0<|N(B)|\le 6d Z^2$. Coprimality implies $Z^2\mid N(B)$. Adjust the sign to write $N(B)=kZ^2$ with $1\le k\le 6d$.
2. For any prime $p\mid k$, [PureRing.lean](../../lean/PureRing.lean) supplies a common divisor of $B,D$ of norm $p$ using a table of lifts of the roots of $t^3=d$ modulo $p$. Lean checks **every** required prime and root up to $6d$. Cancel the divisor and repeat until $k=1$. The lift proves $AB^3=Z^3 C$ with $C$ integral and $N(C)=m$. Reduction modulo 3 forces the coefficient of $\alpha^2$ in $C$ to vanish modulo 3.
3. [PureRule.lean](../../lean/PureRule.lean) multiplies by powers of a norm-one unit preserving that congruence. Every orbit has a representative in a bounded interval in the real embedding. For Selmer the unit is $109+60\alpha+33\alpha^2$. The bound gives $C=a+b\alpha+c\alpha^2$ with $|a|\le15$, $|b|\le8$, $c\in\{-3,0,3\}$. None of these 1,581 triples has norm 10. The bound is on representatives of all orbits, with no bound on the original variables.

[The search](../../engine/pure_order.py) discovers the coefficient scaling, cubic order, table, unit and bounds. It can handle other coefficients and monomials. Missing table entries or a failed finite exclusion leave that route inconclusive. The proof assumes neither a class number nor a classification of units.

## Fermat at exponent three

Fermat stated the general conjecture. [Euler's historical argument for exponent three](https://mathshistory.st-andrews.ac.uk/HistTopics/Fermat%27s_last_theorem/) had a gap. [Mathlib's formal proof](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/Three.html) first uses residues modulo 9. For the remaining case it descends on the multiplicity of a prime above 3 in the ring of Eisenstein integers.

The engine reuses the formal theorem. It extracts signed monomial powers after removing a common integer factor, proves the change of variables, and returns a disjunction of zero coordinates. The original hypotheses must eliminate every alternative. The same mechanism works for fourth powers with the appropriate sign restriction. This is theorem reuse, distinct from rediscovering the descent.
