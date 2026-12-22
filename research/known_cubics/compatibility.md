# From prime pairs to all primes

**Scope.** The original targets with $q=17,53$ now have closed Lean proofs. This note explains the argument and records where the formal proof uses a different route. It is independent of the disputed projective corollary. The implication from an integer solution to an exceptional prime, the character rules and the finite prime check are separate Lean statements. The [general ideal-class argument](../../lean/ClassCoverage.lean) and [conditional numerical bounds](coverage.py) are formalized. [The principal-ideal step](IdealProjection.lean) is checked for integral ideals with specified projected generators, conditional on the displayed bases. The [common-prime step](Joint.lean) bypasses a simultaneous lift of the initial candidate by pairing generators one prime at a time. The [independent generator claims](SingleFields.lean) are proved from the displayed bases. The [bound below 600](Grid.lean) is checked for any such linked tower. The [prime-power argument](Outside.lean) supplies the bounded ideal witnesses outside 3 and 5. The [direct inverse witnesses](Exceptional.lean) cover the primes above 3 and 5. [LinkedFields.lean](LinkedFields.lean) constructs the tower used in the [parameter theorem](PrimeApplication.lean).

## Statement

Let $a^3=2$, $c^3=5$, $b=ac$, with real roots. Put $K=\mathbb Q(a)$, $L=\mathbb Q(b)$, $F=KL=K(c)$. Write $R=\mathbb Z[b]$.

For a prime $p\nmid 15$ and each root $i^3=2\bmod p$, we claim there is an element $A\in\mathbb Z[a]$ of norm $p$ vanishing at $a=i$ modulo $p$. For **each** root $j^3=10\bmod p$ there must then be an element $B\in R$ of norm $p$ vanishing at $b=j$, with

$$f(A)+g(B)=0\quad\text{in }\mathbb F_3.$$

The two characters are defined below. This is precisely [Compatible](../../lean/PairedNorm.lean) for these orders. The quantifiers matter even at primes where the second cubic has no root.

## Why this proves the two exclusions

Suppose $125x^3+5qy^3+4qz^3=2$ in integers, with $q\equiv8\bmod9$. Modulo 9 this forces $(x,y,z)\equiv(2,2,1)\bmod3$. Take $u=3-b$ for 17 and $u=-3+2b$ for 53. In both cases $N_L(u)=q$. Put

$$A=5x-a,\qquad V=(4z+5y)+(2z+2y)b+(z+y)b^2,\qquad B=-uV.$$

Then $(b-2)V=2z+yb$, so $N_K(A)=125x^3-2=N_L(B)$ is nonzero and prime to 15. The last coefficient of the adjugate of $A$ is 1. Yet $f(A)=1$ and $g(B)=1$.

The [transfer theorem](../../lean/PairedNorm.lean) says that compatibility at every prime divisor of this common norm implies $f(A)+g(B)=0$. Its proof removes a linear, complementary quadratic or scalar factor on the second side and one, two or three matching factors on the first. The primitive adjugate on the first side forces these repeated divisions to use the same root. [Projection.lean](Projection.lean) checks this application, including the integrality of $V$. Thus the claim above suffices. For 71 one may take $u=-9+2b^2$, which has $g(u)=2$. The character sum then vanishes.

## Two small fields

We use the [Eisenstein criterion over discrete valuation rings](https://math.mit.edu/classes/18.785/2021fa/LectureNotes11.pdf#page=1) and the [Minkowski bound](https://math.mit.edu/classes/18.785/2021fa/LectureNotes14.pdf#page=7). All ideals below are in maximal orders.

* $\mathcal O_K=\mathbb Z[a]$. Its polynomial discriminant is $-108$. At 2 the polynomial for $a$ is Eisenstein and at 3 the polynomial for $1+a$ is Eisenstein. No other prime can divide the index.
* Write $w=(1+b+b^2)/3$, $v=w-b$. Direct multiplication gives $w^2=w+b+2$, $w^3=w^2+3w+3$, $(b-1)w=3$, $vw^2=3$. The integral basis candidate $1,b,w$ has discriminant $-300$. Only 2 and 5 could still divide the index, and $b^3-10$ is Eisenstein at both. Thus it is a basis. Both $w$ and $v$ have norm 3. Their primes are distinct since $b$ is a unit at 3.
* For $K$ the Minkowski bound is below 3. The only possible prime ideal needed is $(a)$ of norm 2. For $L$ it is below 5. The prime over 2 is $(b-2)$ of norm 2, and the two primes over 3 are $(w)$ and $(v)$. Thus both class groups are trivial.

In particular $\mathcal O_L/(3)$ is the product of $\mathbb F_3$ at $v$ and $\mathbb F_3[\epsilon]/(\epsilon^2)$ at $w$, where $\epsilon=b-1\equiv-w\bmod w^2$. The suborder $R$ consists exactly of elements having equal residues modulo $v$ and $w$. Indeed $b$ reduces to 1 at both and the equal-residue subring has index 3. The unit $\eta=2w-b-3$ has norm 1 and residues $1,-1$ respectively. Multiplication by $\eta$ if needed therefore puts any generator of an integral ideal prime to 3 into $R$.

## Characters on ideals

At the quadratic prime of $K$ over 5, reduce $a$ to $T$ in $\mathbb F_{25}$ where $T^2=2T+1$. The other factor of $X^3-2$ is $X-3$ modulo 5. For $U+VT\ne0$, define $f$ to be 0 if $V=0$ or $U+V=0$, 1 if $U=0$ or $U=V$, and 2 otherwise. The finite multiplication table verifies additivity under multiplication. In particular cubes map to zero.

At $w$ reduce a local unit of $L$ modulo $w^2$ to $C+D\epsilon$ with $C\ne0$. Let $g=D/C$. On $r+sb+tb^2$ this gives $(s-t)/(r+s+t)$ in $\mathbb F_3$, equal to $(s-t)(r+s+t)$ there. This is additive under multiplication.

[The checked unit bounds](Projection.lean) give zero on every unit of $\mathbb Z[a]$ and $R$ respectively. Every unit of $\mathcal O_L$ has square in $R$ by the equal-residue criterion. Its character therefore also vanishes. Both characters are consequently independent of the generator of an ideal prime to 15. They extend to fractional ideals prime to 15 by taking differences.

For an ideal $I$ of $F$ prime to 15 form the character

$$H(I)=f(N_{F/K}I)+g(N_{F/L}I).$$

Here we use [multiplicativity of ideal norms, agreement on principal ideals and the residue-degree formula](https://math.mit.edu/classes/18.785/2021fa/LectureNotes6.pdf#page=4).

## Principal ideals give zero

[The formal proof](Principal.lean) uses denominator cancellation in the cubic norm formula in place of a local integral basis theorem. [The digit checks](Digits.lean) cover zero residues too. [The unit argument](Units.lean) needs only squares of units in the smaller order. The following is the original local argument.

The polynomial for $c$ is Eisenstein at both primes of $K$ over 5, so $[F:K]=3$, and both primes are totally ramified. In particular the norm of any local unit reduces to a cube at the quadratic prime. This kills the first character.

At $w$ put $t=(1+a)^2/w$. Its polynomial over $L$ is

$$X^3-(3/w)X^2-(9/w^2)X-9/w^3.$$

Indeed $(1+a)^2$ has trace 3, second elementary symmetric function $-9$ and norm 9. Since $3=vw^2$, the three nonleading coefficients have $w$-valuations $1,2,1$. This polynomial is Eisenstein at $w$, and $t$ is integral everywhere. The local integer ring is generated by $t$. Write a local unit as $A+Bt+Ct^2$, with local integral coefficients and $A$ a unit.

Write $e_1=3/w,e_2=-9/w^2,e_3=9/w^3$ for the elementary symmetric functions. Modulo $w^2$ the norm is

$$A^3+A^2B e_1+B^3 e_3.$$

To see this, the omitted terms have factors $e_1^2-2e_2$, $e_2$, $e_1e_2-3e_3$, $e_2^2-2e_1e_3$, $e_1e_3$, $e_2e_3$ or $e_3^2$, all divisible by $w^2$. Now $e_1=vw$ and $e_3=v^2w$, with $v\equiv-1\bmod w$. Since $B^3\equiv B$ and $A^2\equiv1\bmod w$, the last two terms cancel modulo $w^2$. The cube $A^3$ has zero $\epsilon$ coefficient. This kills the second character. Thus $H$ vanishes on all principal fractional ideals prime to 15.

## Why checking primes through 599 suffices

The formal bound uses four successive column replacements. With the notation below the new columns are $w$, $2aw-c^2$, $2a^2w-ac^2$ and $-t$. They replace $a^2c^2$, $c^2$, $ac^2$ and $1$, in that order. Each has coefficient $1/3$ in the direction it replaces. The following lattice argument gives the same bound.

The order $\mathbb Z[a,c]$ has the nine product basis elements $a^i c^j$ for $0\le i,j\le2$. The trace matrix is a tensor product, so the square root of the absolute discriminant of this basis is $(108\cdot675)^{3/2}=19,683,000$.

Adjoin $w,aw,a^2w$ to this lattice. These add an index factor of 27. In fact for $r\in\mathbb Z[a]$ the coefficient of $c^2$ in $rw$ is $ra^2/3$, and $a$ is a unit modulo 3. Thus $rw$ is already in the original lattice exactly when $3\mid r$. Adjoining $t$ adds another factor of 3. We have $3t=(1+a)^2(b-1)$ in the original lattice, while $t$ has no $c^2$ term and its constant coefficient $-(1+a)^2/3$ is outside $\mathbb Z[a]$. The enlarged lattice is integral, whether or not it is the entire maximal order. Consequently $\sqrt{|D_F|}\le243,000$.

There is one real embedding and four complex pairs. Every class contains an integral ideal of norm at most

$$\frac{9!}{9^9}\left(\frac4\pi\right)^4 243,000 < 600.$$

The strict inequality already follows from $\pi>3.14$. Thus prime ideals of norm at most 599 generate the class group.

We must replace the primes above 3 and 5 in this generating set by primes away from 15. The following is the original argument. The [formal proof](README.md#representing-exceptional-primes) uses four elements and verifies coverage directly.

* Over 5 the two primes of $K$ remain single and totally ramified in $F$. The ideal $(c)$ is their product in $F$. Also $N_{F/\mathbb Q}(1+a^2+c)=460=2^2\cdot5\cdot23$, by first taking $(1+a^2)^3+5$ in $K$. This expresses the class of the degree-one prime above 5 using primes above 2 and 23, of norms at most 23. The relation from $c$ then gives the other class.
* Over 3 the two primes of $L$ each ramify totally in $F/L$. At $w$ this follows from $t$, and at $v$ from the Eisenstein polynomial for $1+a$. Call the primes above them $W,V$. The ideal of $1+a$ is $W^2V$ since $(1+a)^3$ is 3 times a unit. The element $t-w$ has valuation one at $W$ and is a unit at $V$. Its norm to $L$ is $(9+9w^2+3w^4-w^6)/w^3$ and its rational norm is $-768=-3\cdot2^8$. Thus $[W]$ is generated by primes above 2 of norm at most 256. The relation from $1+a$ gives $[V]$.

It suffices, then, to kill $H$ on prime ideals away from 15 of norm at most 599.

## From the finite check to all root pairs

The formal proof avoids a classification of residue degrees. The [prime-power theorem](../../lean/PairedNorm.lean) uses primitivity at norm $p$ and a common character value for chosen lifts at higher powers. [Outside.lean](Outside.lean) checks that the paired table suffices at every prime whose square lies in range. The following is the original residue-degree argument.

The [finite certificate](paired.py) checks 102 first roots, 63 second roots where a first root exists, and all 75 required pairings for $p\le599$, $p\nmid15$. Each lift has norm $p$ and evaluates to zero at its root, hence generates the corresponding degree-one prime ideal. For an ideal above $p$ in $F$ write $r$ for its absolute residue degree. If the projected prime has residue degree $f$, the relative ideal norm is that prime raised to $r/f$.

* At 2 the unique primes in the two subfields have degree one. Both projected characters are multiplied by $r$ and the table gives cancellation.
* For $p\nmid30$, the two cubic orders are maximal locally, and the product basis for $K,L$ has discriminant prime to $p$. The algebra modulo $p$ is the tensor product of the two cubic algebras. Thus residue degrees are least common multiples of the two projected degrees. Equivalently use [Dedekind–Kummer](https://math.mit.edu/classes/18.785/2021fa/LectureNotes6.pdf#page=9) and the tensor product of finite fields.
* For $p\equiv2\bmod3$ both cubics have one linear factor and one irreducible quadratic. Each quadratic prime has character the negative of the linear one, since their product is $(p)$. Its contribution when $r=2$ is thus twice the linear character in $\mathbb F_3$. Both projections contribute $r$ times the respective linear characters, which cancel.
* For $p\equiv1\bmod3$ each cubic splits completely or is irreducible. If both split, $r=1$ and the table applies directly. Otherwise $r=3$. An inert projection is generated by the scalar $p$, and any linear projection is cubed. Both contributions vanish.

This proves vanishing on a set of ideal classes generating the whole class group, with representatives prime to 15. Any fractional ideal prime to 15 differs from a product of powers of those representatives by a principal fractional ideal also prime to 15. Hence $H$ is identically zero there.

Finally take any $p\nmid15$. For $p>599$, any pair of roots gives a degree-one prime in $F$ by the same tensor description. Its norms to the two subfields are exactly the specified linear primes. Choose generators of norm $p$, adjusting the $L$ generator by $\eta$ to lie in $R$ if necessary and the signs by $-1$. Their characters cancel. For each fixed first root the generator can be chosen once because units have zero character. If no second root exists, the first generator still exists by class number one of $K$. The finite check covers all smaller primes. This is the required compatibility.

**Verification.** [The tower replay](tower.py) exports the full integer statements as `Check.primeA` and `Check.primeB`. The separate root `Check.primeCSilent` verifies the zero character sum at 71. No exclusion at 71 follows.
