# Gödel · Integer obstructions beyond compatible residues

**All seven unrestricted equations remain open.** Fixing one coordinate $z$ leaves the equation $x^3+y^3=k-z^3$. For each of the seven, this experiment certifies arbitrarily large $|z|$ where that equation has compatible solutions at every positive modulus but no integer pair. There is also a checked limit on how far the argument extends.

## One concrete exclusion

Take $k=114$ and $z=66{,}407{,}583{,}497{,}327{,}836{,}883$. Write $N=k-z^3$. A divisor of $N$ is

$$r=71{,}379{,}712{,}406{,}811{,}738{,}311
=101·107·113·131·137·173·227·239·347.$$

Cubing is injective modulo every prime in this product, so $r$ divides $x+y$. The identity

$$4N=(x+y)((x+y)^2+3(x-y)^2)$$

fixes the sign and gives $|x+y|^3≤4|N|$. Here $r^3≤4|N|<8r^3$. Consequently $x+y=-r$. Substitution gives $x^3+(-r-x)^3≠N$ modulo 5 for every $x$. This rules out every signed integer pair at that coordinate.

The original binary equation has a compatible family of solutions even with both coordinates fixed to specified residues modulo $27k$. The contradiction requires the **exact** pair sum. Its forced value agrees with the prescribed sum modulo $27k$.

| $k$ | Excluded $z$ | Forced signed sum | Contradiction modulo |
|---:|---:|---:|---:|
| 114 | 66407583497327836883 | −71379712406811738311 | 5 |
| 390 | −243307402691860468133 | 244552982618625801773 | 7 |
| 627 | 227579941783474142372 | −324791872046238772619 | 13 |
| 633 | −2893984451598030201764 | 2990421278460333595121 | 11 |
| 732 | −247677202115672906159 | 331548407656113714239 | 13 |
| 921 | −1609444575198680032178 | 1727540746270037121989 | 19 |
| 975 | −211787257368062786984 | 329824253750835714509 | 19 |

[Joint.lean](Joint.lean) checks an initial pair $x_0,y_0$ solving the congruence modulo $81k$, with $x_0+y_0$ equal to the displayed sum. It lifts one coordinate while retaining both residues modulo $27k$, then combines the answers with the other primes. The proof of exclusion applies to all integer pairs, including those outside the prescribed residues.

### Cubic reciprocity

Each example also passes [Booker and Sutherland, Definition 3.1 and Lemma 3.2](https://arxiv.org/pdf/2007.01209#page=8) for $d=|x_0+y_0|$ and the displayed $z$. This comparison uses the published definition. The separate [field computation](check_symbols.py) evaluates all three characters as 1 on every example.

To see the choice of residues, put $D=k/3$ and choose $ε=±1$ with $k≡3ε$ modulo 9. We require $x_0≡0$ and $y_0≡-z$ modulo $D$, with $y_0$ a unit there. For the first two pairs the numerator in the cubic symbol is a rational unit times $ζ_3^{-1}$ modulo $D$. For the last it is a rational unit times $ζ_3-ζ_3^{-1}$, whose square is rational. The exponent corrections in `SymbolInputs` account for the $ζ_3^{-1}$ factor. Lean checks the integer hypotheses and the exclusion. The external reciprocity law and Python symbol check are outside the Lean proof. The unbounded theorem below makes no reciprocity claim.

## From one coordinate to infinitely many

[BinaryLocal.lean](../../lean/BinaryLocal.lean) supplies a sufficient condition for any binary sum of cubes to be soluble at every modulus. It suffices to have a pair modulo 9 with the first coordinate prime to 3 and another modulo 7 with the first coordinate prime to 7. At primes $p=3s+1>7$ a finite-field argument uses two weighted sums to force $p$ to divide 21 if a residue were missing. The proof lifts a unit coordinate at prime powers and combines the results. [Coherent.lean](../godel/Coherent.lean) then supplies a single compatible family.

[Offset.lean](Offset.lean) constructs arbitrarily large moduli $r$ with bijective cubing and $r≡1$ modulo a chosen test modulus. Let $0≤t<r$ be the cube root of $k$ modulo $r$. For $z=t+jr$ with $|z|>k$ and $r^3>4k$, any integer solution has $|x+y|=mr$ for a positive integer $m$ with

$$m^3≤4\max(-j,j+1)^3.$$

The [search](replay.py) splits the residue of $t$ only where necessary. Each leaf selects a shift $j$ and supplies the two local witnesses. The checker excludes every possible $m$ using the sign, the identity modulo 27 and small congruences after fixing the sum. A plan must handle every residue of $t$. It chooses **one shift** there. Since $r$ divides the nonzero integer $k-z^3$, bounded $|z|$ cannot work for unbounded $r$.

The same plans work for all positive targets congruent to 114, 390 or 975 modulo 189, and to 627, 633, 732 or 921 modulo 12285, respectively. All 1,373 leaves across the seven plans are checked in Lean. The represented controls 3 and 6 have separate plans and checked triples $(-5,4,4)$ and $(-1,-1,2)$.

## What survives

[Surviving.lean](Surviving.lean) tests the other quantifier. Put $M=5{,}135{,}130$, a multiple of all the small moduli used here. The proof finds a seed $d$ equal to 1 or 17 for each target. There are arbitrarily large $r$ with bijective cubing and $r≡1$ modulo $3Md$. For **every** such positive $r$ there are arbitrarily large positive $z$ and negative $s$ satisfying

$$r \mid s,\qquad s \mid k-z^3,\qquad s(k-z^3)>0,\qquad |s|^3≤4|k-z^3|.$$

A compatible family solves the binary congruences at all moduli and its sums agree with $s$ modulo $M$. This leaves open whether the sum can equal $s$ over the integers. The theorem chooses $r$ before $z$. The next experiment allows the prime tests to depend on the residual.

## Choosing tests after seeing the residual

[Adaptive.lean](Adaptive.lean) certifies a stronger limitation for all seven targets and the represented control $282=(-5)^3+4^3+7^3$. Write $N=k-z^3$ and $L=\operatorname{lcm}(1,\ldots,343)$. There are splits $N=sq$ with $|z|,|s|,q$ simultaneously above any threshold, $\gcd(s,q)=1$ and $q>s^2$. For each split the same signed sum $s$ satisfies all of the following.

* A single family of pairs $(x_m,y_m)$ is compatible under reduction. At every positive $m$, the cubes sum to $N$ modulo $m$ and the pair sums to $s$ modulo $(L|N|)^m$. This covers all powers of **every prime through 343 and every prime dividing the residual**, including primes chosen after seeing it.
* The only divisor of $N$ with bijective cubing is 1. The earlier permutation test has no nontrivial choice here.
* No integer pair of sum $s$ works. [Outside.lean](Outside.lean) proves there is a prime $p>343$ with $p\nmid N$ and a power $p^e$ at which even the two simultaneous congruences for the sum and cubes fail.

The [progression](../../pilots/three_cubes/SquareFamilies.lean) now keeps the same square witness through the family and prescribes $q\equiv3$ at every prime of $s$. This gives a root 2 for $4q-s^2\equiv3w^2$. At primes of $q$, a nontrivial cube root of unity supplies a root. [Residual.lean](Residual.lean) lifts and combines these witnesses. At the small primes the search reserves enough precision to remove singular factors before lifting.

### A complete criterion for a given split

[SquareSupport.lean](../../lean/SquareSupport.lean) proves a general fact. A nonnegative integer $T$ is a square exactly when it is a square modulo $T^2$, with modulus zero interpreted as equality. If it fails, some $p^e\mid T^2$ with $p$ prime dividing $T$ already detects failure. The proof removes prime squares by induction.

For every integer $k$, the generated theorem `Checked.criterion` proves that no integer triple exists **if and only if** every split

$$k-z^3=sq,\qquad 4q-s^2=3T,\qquad T\ge0$$

has such a failing prime power. Here $z,s,q$ range over all signed integers, including zero, without a coprimality assumption. An actual triple gives $s=x+y$, $q=x^2-xy+y^2$ and $T=(x-y)^2$. Conversely an exact square gives the required parity and reconstructs the pair. Unlike a fixed list of modular tests, the test modulus depends on the split.

The family proof supplies this failure for particular unbounded sets of splits. **It does not supply it for every split.** The control 282 has the same families alongside an actual solution.

### A small example for 114

Take $z=-937$, so $N=822657067$. The size bound gives $0<x+y<1488$ for an integer pair. No integer from 2 through 1487 divides $N$, leaving only $s=1$. The sum is compatible to arbitrary precision at all primes through **19** and every prime of $N$. But $T=(4N-1)/3=1096876089$ is divisible by 71 and not by $71^2$. No square has that property. The root `Checked.small` certifies the compatible family and excludes **all** integer pairs at this coordinate. The cutoff 343 belongs to the separate unbounded construction.

## Reproduce

After [installation](../../README.md#install), run from the repository root. Fetch the extra mathlib modules once if needed.

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.Fintype.Pi Mathlib.Data.Nat.Factorial.Basic
run=$(mktemp -d)
lake env python3 -BS research/offsets/replay.py --out "$run/offsets"
lake env python3 -BS recheck.py "$run/offsets"
python3 -BS research/offsets/check_symbols.py "$run/offsets"
lake env python3 -BS research/offsets/survivors.py --out "$run/survivors"
lake env python3 -BS recheck.py "$run/survivors"
lake env python3 -BS research/offsets/adaptive.py --out "$run/adaptive"
lake env python3 -BS recheck.py "$run/adaptive"
```

Expect 16 roots for the plans and concrete cases, 9 for the preselected divisors, 13 for the adaptive tests, and seven `UNKNOWN` original obligations in each export. The search budgets limit certificate discovery. They impose no bounds on integer pairs in checked exclusions. This research module leaves default proof search unchanged.
