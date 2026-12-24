# Adynatos additive proof

The full argument behind [additive factorization](additive-factorization.md).

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

## Equivalence over all signed integers

Fix $k=3n$. Write $S=x+y+z$. Since $x^3\equiv x\pmod3$, a solution has $S=3t$. Set $a=-(y+z)$ and $b=-(x+z)$. The identity

$$S^3-k=3(x+y)(y+z)(z+x)$$

turns the original question into

$$ab(a+b+6t)=9t^3-n.$$

Conversely, from any integral solution take $x=3t+a$, $y=3t+b$, $z=-3t-a-b$. Swapping the first two is immaterial. [Exact.lean](../Exact.lean) checks both directions. The engine tested this equation modulo every integer from 2 through 256. At every target a residue solution existed for each individual modulus. [Saved examples](../evidence/inputs.json) record the witnesses. They may change with the modulus.

## Using the additive equality

For the positive factorization write $s=|S|$, $K=k$ for positive $S$ and $K=-k$ for negative $S$. The previously verified reduction gives

$$a,b,c>0,\quad c=a+b+2s,\quad abc=N=(s^3-K)/3.$$

Here $a,b,c$ are the absolute pair sums after reordering. The general assignment rule uses a nonnegative offset $L$ in place of $2s$. Suppose $N=RM$ and a single factor is a multiple $hR$, $h>0$. This always happens if $R$ is prime. Order the two remaining factors as $0<X\le Y$. Then $M=hXY$ and either

$$Y=hR+X+L\quad\text{or}\quad hR=X+Y+L.$$

The rule retains this disjunction throughout. Both alternatives imply

$$h(hR-L)\le2M,\qquad hX(R-L)\le2M.$$

For a fixed input the first inequality gives a finite range for $h$. Each surviving $h$ must divide $M$. The corresponding square tests are

$$(hR+L)^2+4M/h\quad\text{and}\quad(hR-L)^2-4M/h.$$

If neither is a square at any allowed $h$, the assignment is impossible. A surviving square alone would not prove an original solution. See [Allocation.lean](../lean/Allocation.lean).

For $k=114,S=4104$ we have $N=23,040,972,250=24,623\cdot935,750$ and $L=8208$. The first factor is prime. The bound gives $h\le 8$. The divisors of $M$ in this range are 1, 2 and 5. All six square tests fail. [Fixed.lean](../Fixed.lean) proves the transfer directly to the original equation for all examples. The inequality $(2S)^3<27N$ excludes three nonnegative pair sums by the arithmetic-geometric mean inequality. The other sign pattern gives two negative and one positive pair sum, hence the positive factorization.

## A restriction for arbitrarily large totals

Let $R>2s$ divide a single factor. This includes every prime divisor of $N$ above $2s$ and the largest factor $c$ itself. Choose any integer $q$, put $e=R-qs$ and $E=|e|$, and choose an integer $B$ with

$$2M\le B(R-2s).$$

The smallest such $B$ is the ceiling of the quotient. [Pin.lean](../lean/Pin.lean) proves the two linked bounds, specialized in [Joint.lean](../Joint.lean),

$$R\le |e^3+Kq^3|,\qquad s\le k+3B^2 E(E+1).$$

The first follows from $R\mid e^3+Kq^3$. Equality of the expression to zero would make $K$ a rational cube, hence an integer cube. The second follows by reducing the additive alternatives modulo $s$. For one of $v=\pm he$ we have $s\mid K+3Xv(v+X)$. If this expression vanished, $(X,v,-X-v)$ would be a representation of $K$ with total zero, excluded by the earlier verified result. Since $hX\le B$, both $h$ and $X$ are at most $B$, giving the inequality.

Eliminating $B$ gives a bound independent of the factorization. [Distance.lean](../Distance.lean) proves that for every such $R$ and every integer $q$,

$$s\le E^3\qquad\text{or}\qquad s\le k+192k^2E(E+1).$$

For a fixed distance $E$ from a multiple of $s$, this bounds the total. The proof first separates $E^3\ge s$ and $E=0$. Otherwise $0<E<s$ and $q>0$. When $R<4s$, the first linked bound gives $q\le4$ and $s<64k$. When $R\ge4s$, the inequalities $R\le2kq^3$ and $4qs\le5R$ give $s^3\le4kR^2$. Then $B=8k$ suffices. Large distances still leave candidates.

## The family from the previous test

For $j\ge1$ put $u=2j$ and $S=s=ku^2$. The previous cofactor test allowed the entire family since

$$N=(k/3)(ku^3-1)(ku^3+1).$$

The two odd factors differ by two, hence are coprime. Removing any one prime power leaves at least one of them intact. That calculation alone omitted the additive equality.

Substituting $t=4nj^2$ into the exact signed equation now gives

$$ab(a+b+8kj^2)=64nk^2j^6-n.$$

The generic [modular solver](../lean/Balance.lean) excludes every $j$ for 390 modulo 9. For the four odd targets the total has the wrong parity. The two remaining targets have the restrictions listed in [the results](additive-factorization.md).

For either $R=ku^3\pm1$ we have $R=us\pm1$, so $E=1$. If $j>40$, then $u\ge82$ and $2M\le k(R-2s)$. The bound with $B=k$ would force $s\le k+6k^2$, contradicting $s=ku^2$ for $k<1000$. For $1\le j\le40$, Lean checks both divisors using the finite assignment rule with $h\le30$. Thus neither $R$ can divide any single factor. In particular both must be composite if a positive factorization exists. This condition is necessary only. The numbers may still split across multiple factors.

## Remaining gap

A complete exclusion must prevent every signed factorization or cover all remaining $s$ and all ways to distribute the prime powers of $N$. The new tests do not provide that coverage. The restricted family does not exhaust the possible signed totals. No probability of impossibility follows from the number of exclusions.
