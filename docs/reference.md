# Adynatos reference

The declaration format, search rules, outputs, limits and coverage. Run every command from the repository root.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

## Problem manifests

[manifest.py](../manifest.py) implements the integer and natural number subset of the [Nietslov v1 declaration](https://github.com/Porismo/Nietslov/pull/143) with two Adynatos goals. A document has one goal. Keep prose, proof hints, solutions and search limits outside it. Unknown or duplicate keys, unsupported domains and unsupported expressions fail compilation. The direct Lean interface remains available separately.

```yaml
version: 1
unknowns: {a: natural, b: natural}
constraints:
  - even(a)
  - even(b)
goal: {prove: even(a + b)}
```

The compiler introduces a denial of the conclusion for `prove`. The resulting claim is `∀ a b : ℕ, Even a → Even b → ¬ Even (a+b) → False`. Use `goal: {impossible: true}` to refute the constraints directly. This goal requires at least one constraint. A single assignment satisfying all constraints would refute an impossibility claim.

| Field | Accepted input |
|---|---|
| `version` | Integer 1 |
| `given` | Integer constants of magnitude below $2^{63}$, inclusive ranges such as `1..n` and nonempty lists of up to 256 integers |
| `unknowns` | A mapping from names to `natural` (includes zero), or to `integer`, `positive_integer`, finite lists, ranges or named finite domains. Use one arithmetic type per document. |
| `definitions` | Named scalar expressions such as `q: {value: x^2 + y^2}`. Only earlier definitions are in scope. |
| `constraints` | Up to 256 formulas, all required |
| `goal` | `{prove: "formula"}` or `{impossible: true}` |

Names start with an ASCII letter and contain up to 24 ASCII letters, digits or underscores. Domain, predicate and logical operator names are reserved. Up to 256 names may appear. Use explicit multiplication, parentheses, `+`, `*`, `^` with a literal or given exponent from 0 to 32, and integer `-`. Natural subtraction is rejected to avoid accidental truncation. Use `= != < <= > >=`, `even(x)`, `odd(x)`, `divides(d,x)`, `prime(n)` for naturals, and `not`, `and`, `or`. Use at most 256 tokens per expression. Only this grammar reaches the Lean emitter. Indexed families, general functions, optimization and counting are unsupported.

JSON uses the standard library. For YAML, install PyYAML 6 in a virtual environment and omit the Python `-S` flag. Use lowercase booleans. Tags, aliases and multiple documents are rejected.

```sh
run=$(mktemp -d)
python3 -m venv "$run/env"
"$run/env/bin/python" -m pip install 'PyYAML>=6,<7'
"$run/env/bin/python" -B manifest.py compile_manifest benchmarks/even.yaml
lake env "$run/env/bin/python" -B manifest.py manifest benchmarks/even.yaml --out "$run/proof"
lake env "$run/env/bin/python" -B manifest.py verify benchmarks/even.yaml --out "$run/proof"
```

The Python functions `compile_manifest(doc)`, `manifest(doc, out, depth=3)` and `verify(doc, out)` use parsed mappings. The CLI accepts a file. For a named batch, use `--batch` on each command or call `compile_batch(docs)` and pass `batch=True` to search and replay. Retain the batch order. Input and compiled text each have a 2 MiB limit. Only search accepts `--depth`.

Replay uses the pinned toolchain. It compiles the original declarations again, exports the expected propositions in a fresh directory, matches the start of the proof export byte for byte and checks each proved theorem's type against its exported target expression. Target names bind the case key and the SHA-256 digest of the parsed declaration in sorted compact JSON. Whitespace outside formula strings is immaterial. Nanoda checks the proof. Replay never runs Lean source from the evidence directory. `valid` applies only to the proved entries. An all-unknown run has no proof to verify.

## Theorem search

Adynatos converts each implication into a way to refute inconsistent hypotheses. If a theorem proves B from A, then evidence for A and a denial of B give a contradiction. An equivalence supplies both directions. All original hypotheses, parameters and typeclass requirements stay in the proof.

[`theorems.py`](../theorems.py) accepts a nonempty JSON object. Each key must start with an ASCII letter and contain only ASCII letters, digits or underscores. Each value is trusted Lean source using the imports in [Catalogue.lean](../lean/AdynatosCatalogue.lean). See [theorem_cases.json](../theorem_cases.json) for examples involving natural numbers, integers, sets and functions.

With no arguments, `theorems.py` reads `theorem_cases.json`, allows three rounds and writes to `theorem_run`. Choose a fresh directory for each run. [`Probe.lean`](../lean/Probe.lean) tries increasing round limits from one to `--depth`. It enables cooperation on the final attempt, so the recorded depth is the first successful attempt under this schedule. It does not measure the shortest possible proof.

| Output | Contents |
|---|---|
| `inputs.json` | Claims supplied to the search |
| `audit.json` | Per-claim results, round limit, proof format and checker results |
| `search.log` | Lean search output, including the individual probe records |
| `Claims.lean` | The successful theorems, if any |
| `proof.ndjson.gz` | Exported declarations for replay when at least one proof succeeds |

The exporter first tries ordinary Lean proof terms. If the printed expressions do not elaborate independently, it can replay the tactic from the supplied local Lean sources. Both forms must pass Lean and Nanoda. Only propositional extensionality, classical choice and quotient soundness are permitted as axioms. A run with no successful proofs records `NO_CLAIMS` for both checkers.

## Use the tactic in Lean

The tactic introduces the hypotheses and searches for a contradiction. To call it from your own Lake package, require Adynatos in its `lakefile.toml`:

```toml
[[require]]
name = "adynatos"
git = "https://github.com/Porismo/Adynatos.git"
rev = "main"
```

Your package must use Lean 4.37.0, the version in [`lean-toolchain`](../lean-toolchain), and it takes mathlib at the commit Adynatos pins. Name a commit as `rev` for a build you can repeat. Then fetch mathlib's compiled files and build:

```sh
lake update adynatos
lake exe cache get
lake build
```

Import `Adynatos` in any file of your package. This example proves that a prime natural number exceeds its integer square root:

```lean
import Adynatos

set_option maxHeartbeats 0 in
example (n : ℕ) (h : n.Prime) (denied : ¬ n.sqrt < n) : False := by
  adynatos 2
```

Lean reports `Adynatos used [Nat.Prime.one_lt, Nat.sqrt_lt_self]`. In this repository, `lake build` builds the same library from [`lean/Adynatos.lean`](../lean/Adynatos.lean).

The tactic searches for a contradiction in the local hypotheses. It unifies typed expressions, fills other premises from available facts, checks closed decidable side conditions and feeds consequences into later rounds. It tries general patterns against the initial goal and limits further expansion to premises with a fixed head. Each round permits up to 1,800 targeted attempts, 12 candidate goals per match and 64 new facts. Each forward step tries up to 100 supported matches per fact. Rounds count successive layers, so a proof can use several independent results from the same layer. The engine is incomplete. Its rules contain no reference to the pilot problems or their answers.

## Run the engine from your own package

The `adynatos` command runs the engine without a checkout of this repository. Install it with pip, in any environment with Python 3.10 or later:

```sh
pip install git+https://github.com/Porismo/Adynatos.git
```

Run it with `lake env` in a Lake package that requires Adynatos, as [above](#use-the-tactic-in-lean). That environment provides Lean, leanexport, Nanoda and mathlib. To try it, copy [`benchmarks/circle.json`](../benchmarks/circle.json) into your package, then prove the claim from the [quickstart](../README.md#quickstart), check it against its declaration and rebuild it from its sources:

```sh
lake env adynatos manifest circle.json --out circle-proof
lake env adynatos verify circle.json --out circle-proof
lake env adynatos recheck --rebuild circle-proof
```

`adynatos manifest`, `compile_manifest` and `verify` run those operations of [`manifest.py`](../manifest.py). Every other command runs the script of the same name with the same arguments:

- `theorems`, `recheck`, `catalogue`, `benchmark` and `reduce_claims` from the repository root;
- `prove`, `check`, `exact_partition`, `family_cover`, `root_spacing` and `finite_rules` from [`engine/`](../engine).

`adynatos --help` lists them. The engine and the Lean modules it compiles come with the package, so they should match the Adynatos your package requires. To pin both, name the same commit in the pip URL, as `git+https://github.com/Porismo/Adynatos.git@COMMIT`, and as `rev` in your `lakefile.toml`.

## Cooperative search

A branch maintains a queue of new facts, a set of proposition expressions with annotations removed, and the Lean proof of each fact. It processes new facts until the queue drains, a contradiction appears or the round budget expires. It skips duplicate expressions. This is bounded saturation. Exhausting it yields `UNKNOWN`.

On the last batch attempt, or directly in `adynatos`, Lean’s [Grind](https://lean-lang.org/doc/reference/latest/The--grind--tactic/) can close a goal, prove intermediate equalities, or use up to 24 short derived facts alongside the hypotheses. A query allows eight branches, three E-matching rounds and 100 instances. The search proposes up to 12 equalities among ten terms in contexts with order constraints. It also decomposes conjunctions, tests the integers 0, 1 and −1 against denied existentials and subtracts pairs of the first five input integer equations. These results enter the same queue as indexed theorems. Disjunctions and existentials in the context allow up to three nested case splits. All branches must close.

The Python batch driver can synthesize a [descent lemma](../benchmarks/README.md) from elaborated integer equations. `Steps.lean` contains those proofs. After quadratic descent the driver can try [forced affine substitutions](../benchmarks/README.md#integral-descent-by-substitution). `dilation.json` records those attempts, including partial chains. Only a closed chain with a Lean proof can supply a lemma. The next search tries [variable divisors](../benchmarks/README.md#descent-with-variable-divisors) from integer divisibility hypotheses and binary norm equations. The Lean tactic accepts `using Name` followed by zero-based binder positions to specialize a theorem already in scope. It can take multiple such arguments. Each specialization has a proof and leaves the original claim unchanged.

`--facts` loads a trusted local export from `engine/prove.py --lean DIR --nanoda`. It checks the hashes, replays the prior export with Nanoda and recompiles its Lean sources. Only named `Certified.result` proofs enter the search. Use this flag only with trusted files, since recompilation executes Lean metaprograms. Earlier `UNKNOWN` outcomes supply no facts. Every new successful claim goes through the usual axiom audit and independent export check.

If the descent attempts fail, the batch driver looks for [exhaustive alternatives](../benchmarks/README.md#exhaustive-arithmetic-cases). It can derive a finite set of signed divisors, bound a coordinate by completing squares, find a bounded integer root by Vieta's formulas, or split a zero product. The search saves partial trees in `exhaustive.json` when it finds a partition. Only a complete tree can supply a lemma to Lean. The final verdict comes from `audit.json`.

Another fallback recognizes an integer sum and product on the same three variables. It proves a bound on the smallest absolute factor, then excludes each admissible signed divisor by a square gap. It tries nonzero products with absolute value below $1025^3$. See [exhaustive refutation](https://github.com/Porismo/Adynatos-research/blob/main/research/refutation/README.md) for proof replay and the separate finite constraint interface.

For equal odd powers $x^n+y^n=N$ with nonzero constant $N$, the [next search](../engine/forced.py) finds primes dividing $N$ for which raising to the $n$th power permutes the residues. Their product $r$ must divide $x+y$. Lean verifies $|x+y|^n\le 2^{n-1}|N|$ and checks every possible multiple of $r$ against consecutive values of the right parity for $|x-y|$. The batch driver recognizes degrees 3, 5 and 7. It tries primes up to 1,024 and at most 128 multiples. If those limits prevent complete coverage, the method provides no proof. See the [examples and replay commands](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#which-factorizations-can-be-eliminated).

The [square search](../engine/square_tail.py) recognizes $a y^2=(b x^2+r)^3+c$ after expanding either equation orientation. When $a=A m^2$ and $b=A n^2$ with $A,m,n>0$, it sets $t=n|x|$. For $c\ne0$, the [gap lemma](../lean/NearSquare.lean) excludes every $t\ge4$ with $4|c|<At^2$ and $4r^2<At$. Lean checks the finite interval left over, including zero and both signs. The driver declines intervals requiring more than 128 nonnegative inputs or containing a solution.

The [benchmark](../benchmarks/square_tail.json) includes four selected instances of this one family, each soluble modulo every integer from 2 through 256, and three soluble controls.

For $a y^n=F$ the [power-gap search](../engine/power_gap.py) can use several parameters. It cancels successive leading monomials of $F-aq^n$ in graded lexicographic order, starting with an exact rational root of the leading term. For each truncation $q=P/L$ it tries to prove

$$a(P-1)^n<L^n F<a(P+1)^n,\qquad L^n F\ne aP^n.$$

With $a,P>0$ the [Lean theorem](../lean/PowerGap.lean) rules out every integer $y$, including negative values. Strict inequalities follow from positive constant terms and nonnegative coefficients. For the middle value the search also tries divisibility by the gcd of the nonconstant coefficients of the residual. Any required sign conditions become explicit hypotheses. A caller can search for a shifted tail and must justify its coverage, as in the [cube pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#excluding-the-entire-constructed-range). Failure to find a certificate leaves this method inconclusive.

The [power examples](../benchmarks/power_gap.json) include a product of four terms in arithmetic progression with positive step $d=u+1$ and first term $x+d^2\ge d^2$. The three soluble controls hit the center, the next power or a negative input outside the proposed bound.

```sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases benchmarks/square_tail.json --out "$run/tails"
lake env python3 -BS recheck.py "$run/tails"
lake env python3 -BS theorems.py --cases benchmarks/power_gap.json --out "$run/powers"
lake env python3 -BS recheck.py "$run/powers"
```

The [quadratic divisor search](../engine/quadratic_divisor.py) tries shifts $r=0,\pm1,\pm2$ where substituting $x=r$ into $P$ leaves $ay^2+c$. At a solution, both factors in $P(x)-P(r)=(x-r)Q$ divide $(ay)^2+ac$. The [Lean proof](../lean/QuadraticDivisor.lean) checks that the equation forces an odd divisor $d$ with Jacobi symbol $(-ac\mid |d|)=-1$. This contradicts the square congruence modulo $|d|$.

For example, $y^2=x^3-5$ forces $x\equiv1\pmod4$. The shift $r=1$ gives $(x-1)(x^2+x+1)=y^2+4$. The second factor is positive and congruent to three modulo four, so the Jacobi symbol of $-4$ at this factor is $-1$.

The search tries at most four variables, 24 terms, moduli through 16 and 512 residue assignments per modulus. It can remove one factor of four from the symbol's numerator. For a negative numerator it proves the factor positive by completing squares, using the product identity when necessary. For a positive numerator it checks both signs. The bounds limit discovery only.

The [norm factor search](../engine/norm_factor.py) completes two independent squares in a three-variable equation to obtain $u^2-av^2=g d(x)e(x)$. If one positive odd factor has Jacobi symbol $-1$ for $a$, the [Lean proof](../lean/NormFactor.lean) finds a prime with the same symbol dividing both $gd$ and $ge$. A polynomial identity $sd+te=k$ limits these primes to divisors of $gk$. Lean checks the prime list and excludes each candidate by its symbol or a residue calculation. The choice of factor can depend on $x$ modulo the search modulus.

For example, $y^2+z^2=x^4-4$ forces $x$ odd, since two squares cannot sum to 12 modulo 16. Then $x^2+2$ is positive and congruent to three modulo four. Its Jacobi symbol for $-1$ forces an odd prime shared with $x^2-2$, but the factors differ by four.

Search tries equations with at most 24 terms, $0<|a|\le 2$ after removing at most one factor of four, monic quadratic factors with remaining coefficients between $-8$ and $8$, and $0<|gk|\le512$. For each modulus $m$ up to 16 it compares the two sides at fixed $x$, requiring at most $2m^2$ evaluations.

The same search tries shifts $|r|\le4$ in two or three variables when substituting $x=r$ leaves $\pm(y^2+v^2)$ for a positive integer constant $v$. Write $de=y^2+v^2$ with $d=\pm(x-r)$. If $d>0$ and $d\bmod8\in\{3,6,7\}$, its odd part is three modulo four. The norm argument forces an odd prime dividing $d$, $e$ and $v$. Lean checks a polynomial identity $sd+te+wv=1$ that excludes such a prime. To justify the sign, the search either proves $e\ge0$ whenever $d\le0$ or finds two eligible shifts whose divisors sum to a positive constant.

For example, $y^2=x^3+2x-6$ forces $x\equiv5\pmod8$. Then $(x+1)(x^2-x+3)=y^2+9$. The second factor is positive and equals 5 at $x=-1$, so no prime shared by both factors can divide 3. The first factor is six modulo eight.

For three variables the search also tries shifts $|r|\le2$ leaving $\pm(u^2-a)$ for a linear form $u$. If $d=\pm(x-r)$ divides $u^2-a$, so does every integer quotient $d/s$ with $s\mid d$. Different residue classes can use different quotients. Lean checks the divisibility, the coverage of all classes and a negative Jacobi symbol for each odd quotient. When the sign matters the proof must also establish $d>0$.

After optionally removing a factor of four from $a$, the search uses a symbol period $P$ of at most 16. It tries moduli $P,2P,3P,4P,8P$ up to 64 and checks their odd and power-of-two parts separately. Full enumeration is limited to 1,024 assignments per part. Larger tables require the two remaining variables to occur on separate sides of the equation at fixed $x$.

## Quadratic forms with a parameter

When the earlier searches find no step, the [conic search](../engine/conic.py) treats one variable as a parameter $x$. Completing both squares in $Ay^2+Byz+Cz^2+Dy+Ez+F=0$ gives $de=u^2-\Delta v^2$, where $\Delta=B^2-4AC$ and $de=4A(AE^2-BDE+CD^2+\Delta F)$. This identity requires no division by a coefficient that could vanish.

The discriminant can vary with $x$. For example, $1+2y+2y^2+x^2yz+z^2=0$ gives $\Delta=x^4-8$ and $de=8(x^2+2)(x^2-2)$. Modulo $d=x^2+2$, the discriminant is $-4$. The equation forces $x$ odd modulo four, so $d$ is three modulo four. An odd prime that is three modulo four would have to divide both $x^2+2$ and $x^2-2$.

In general the search seeks $\ell^2\Delta-ar^2=dh$. Then $d(\ell^2 e+hv^2)=(\ell u)^2-a(rv)^2$. If the odd part of $|d|$ has Jacobi symbol $-1$ for $a$, the [norm argument](../lean/NormFactor.lean) gives an odd prime dividing $d$, $\ell^2 e+hv^2$ and $rv$. It therefore divides $r\ell^2 e$. Lean checks an identity $sd+tr\ell^2e=k$ and excludes each possible prime dividing $k$.

Discovery tries three variables, nonzero constant term, degree at most four and up to 24 terms. It tests primitive linear and quadratic factors with coefficients bounded by eight, constant or linear square roots with primitive coefficients bounded by four, $0<|a|\le8$ and $0<k\le65536$. It uses the same split moduli through 64, with at most 4,096 assignments per mixed table. The odd quotient may remove a single factor of two. [Tests](../test_conic.py) exercise both signs, shared primes, scaling and solvable controls.

## Discover polynomial reductions

The batch search can infer a common parameter and three affine factors from a ternary cubic, or eliminate variables from a small system and reapply existing proof rules. For checked partial reductions, use [reduce_claims.py](../reduce_claims.py) with a JSON map of coefficient systems. Pass `--follow` with a fresh directory to search the remaining branches and recheck any resulting source theorem. See [the replay and limits](https://github.com/Porismo/Adynatos-research/blob/main/research/reductions/README.md).

## Combining divisor obstructions

The [last fallback](../engine/divisor_cover.py) lets different divisors exclude different signs and residue classes. Alongside the norm identity above, a factor $d$ of $\Delta$ can give a square congruence $d\mid u^2-a(\ell r)^2$. If $\ell^2\mid d$, then $\ell\mid u$. An odd divisor of $|d|/\ell^2$ with Jacobi symbol $-1$ for $a$ would force an odd prime with that symbol to divide $r$. [Lean](../lean/NormFactor.lean) checks the identity, the cancellation and the primes of $r$.

For $6+x^2+x^3-y^2+xyz-z^2=0$, substituting $x=-2$ and $x=2$ gives $x+2\mid(y+z)^2-2$ and $x-2\mid(y-z)^2-18$. The equation forces $x\equiv2\pmod9$, so the second congruence reduces to $(x-2)/9\mid((y-z)/3)^2-2$. Modulo 16 the possible values of $x$ are $4,5,9,12,13$. The first divisor rules out $4,9$ and the reduced second divisor rules out $5,12,13$. In each case the odd part of the absolute divisor is $3$ or $5$ modulo eight.

The search keeps the conic input limits and tries up to three linear divisors or one positive quadratic. It tests residues modulo eight or 16, optionally together with nine. It allows norm factors with leading coefficient through 16, $|a|\le16$ and square congruences with $\ell r\le32$. When the signs needed by two divisors differ between their roots, the search must exclude each remaining integer there by a sum of squares. An uncovered case leaves the claim open. [Tests](../test_divisor_cover.py) include a solvable equation that preserves both congruences.

## Quadratic identities on cubic curves

The [quadratic identity search](../engine/quadratic_identity.py) takes an equation in two variables that is, up to sign, $y^3+a(x)y^2+b(x)y+c(x)=0$ with $c$ of degree four and no term of degree above four in $x$. It looks for a polynomial $H$ and an identity $HT=U^2+dV^2$ that holds on the curve, where $U$ and $V$ depend on $x$ alone. This is the argument of Grechuk and Go, [Certifying non-existence of integer points on curves](https://arxiv.org/abs/2610.18916), Proposition 2. The search finds $H$, $d$ and the identity from the equation alone.

At a solution, if the Jacobi symbol of $-d$ at $H$ is $-1$, some prime $p$ with $(-d\mid p)=-1$ divides $H$. The identity then makes $p$ divide $U$, $V$ and $T$. A Bezout identity $EU+GV=N$ leaves the primes of $N$. The [Lean proof](../lean/QuadraticIdentity.lean) rules out each one by its symbol, or by a sweep that finds no common zero of the equation, $U$, $V$, $H$ and $T$ modulo $p$. The symbol at $H$ comes from the classes of $H$ modulo powers of the primes of $2d$, which Lean checks by evaluating the equation at every residue pair. For $d>0$, $H$ must also be positive. The proof completes a square in $H$, or in $T$ when $H$ is linear.

For example, Grechuk and Go settle $y^3-y=x^4+2x-2$ with $H=y^2-2xy-2y+4x^2+3$, $d=1$ and $N=1216=2^6\cdot19$. The equation forces $H\equiv3\pmod 4$, so a prime that is three modulo four divides $H$, $U$ and $V$. It must be 19, and modulo 19 the equation, $U$ and $V$ have no common zero. The search reaches a simpler identity first, with $H=y+x^2+4$.

For linear $H=\alpha y+\beta(x)$, completing the square gives $4\alpha^2T=\kappa\big((2\alpha^2y+t(x))^2+G(x)\big)$ with $\kappa>0$. When $G$ is negative for some $x$, the proof splits $x$ at two cuts. Beyond each cut, $G$ has nonnegative coefficients as a polynomial in the distance from the cut, so $T\ge0$ there. For each $x$ between the cuts, the equation in $y$ has no root modulo some prime, so the curve has no integer point over that $x$.

When no cut works, for instance when $G$ is negative at every $x$ on one side, the proof uses the curve once more. A second completion gives $4T_0=(\alpha(y+a)-2\beta)^2+\alpha^2W$ with $W=3y^2+2ay+4b-a^2$. At a root $y$ of the cubic, $W=-(y_2-y_3)^2$ for its other two roots, so $W>0$ when they are not real, that is when the discriminant $D(x)$ of the cubic in $y$ is negative. Lean checks $F_y^2W=-D$ on the curve. Since $D\approx-27x^8$, beyond two cuts $-D$ has nonnegative coefficients and a positive constant as a polynomial in the distance from the cut. Each $x$ between the cuts has $G(x)\ge0$, $D(x)<0$ or no integer point over it.

An identity can also settle part of the solutions. Suppose that at every prime of $2d$ but one, $\ell$, each class of $H$ gives the symbol $-1$, and at $\ell$ only some classes do. Then the identity settles the solutions in those classes. Two identities settle the curve when their classes together cover every solution modulo a power of $\ell$. Lean checks the cover by evaluating the equation and both values of $H$ at every residue pair. It then runs the proof of each identity on its own part.

For example, $y^3+xy=x^4+x+4$ has no single identity among the first 150,000 candidates. Modulo 8, $H=y-1$ is odd at the solutions with $y$ even, and with $d=3$ that settles them. Its sign comes from the discriminant, since $G=4x+3$ is negative at every $x<0$. At every solution with $y$ odd, $H=2y+4x+3$ is 3 or 5 modulo 8, and with $d=6$ that settles them.

The search tries $H=\alpha y+\beta(x)$ with $\deg\beta\le2$ and positive semidefinite $H=qy^2+B(x)y+C(x)$ with $\deg B\le1$ and $\deg C\le2$, in order of the sum of their absolute coefficients. For each $H$ it computes the polynomial $r(x)$ and the cofactor $T_0$ with $HT_0=r$ on the curve. A prime $p$ where $r$ has a simple root rules out every $d$ for which $p$ is inert, because $\kappa r=U^2+dV^2$ has no simple root modulo such a prime. Only the $d$ that survive the odd primes below 400 go on to the exact steps: the residue classes, the form $\kappa r=U^2+dV^2$ for an integer $\kappa$, read from a split of the roots of $r$, the cofactor $T$, the sign and the swept primes. The search returns the first single identity. If none settles the curve within the budget, it returns the first pair it found.

The search tries the squarefree $d\ne-1$ of either sign whose primes are at most 13. It stops after 150,000 candidates $H$. The squarefree part of $r$ may have degree up to 12. Residue classes use moduli up to 64 for the prime 2 and up to 81 for odd primes, and swept primes are at most 400. The cuts for the sign, from $G$ or from the discriminant, lie within 64 of zero, at most 40 integers apart, and each empty fibre is shown modulo a prime below 200. A pair is checked modulo the smallest power of its prime that still covers every solution. These bounds limit discovery only. [Tests](../test_quadratic_identity.py) include solvable equations for which the identity of the example, the pair and a sign through the discriminant fail, and a fibre that holds an integer point.

## Composing reductions with methods

Each [method](../engine/registry.py) reads the polynomials of a claim and gives a step that refutes one equation. The registry lists the methods in the order the engine tries them, and the first one with a step wins. A method whose search depends on one polynomial alone can also say what it reads of that polynomial, and when two polynomials are the same search to it. The quadratic identity search says both. It reads a curve $y^3+a(x)y^2+b(x)y+c(x)=0$, and it treats $F(x,y)$ and $F(-x,y)$ alike.

When no method has a step for an equation as written, the engine [looks for a reduction](../engine/compose.py) to an equation that such a method takes and has not searched. A reduction replaces $P=0$ by $Q=0$, with a substitution $s$ and an integer $c\ne0$ such that $Q(s(v))=c\,P(v)$ as polynomials. A solution of $P$ then gives a solution of $Q$, so the method's step for $Q$ refutes $P$. Lean checks the identity with `linear_combination`.

There are two reductions.

- **The mirror $y\mapsto-y$.** The quadratic identity search tries linear $H=\alpha y+\beta(x)$ with $\alpha>0$ only, so the mirrored curve is another search. It has no identity for $x^4+xy+y^3-y^2+1=0$ among its first 150,000 candidates. After $y\mapsto-y$ the seventh candidate, $H=y+x^2$, settles it.
- **The scaling $Y=by$.** It applies when the only term of top degree $n\ge2$ in $y$ is $ay^n$ with $\lvert a\rvert>1$. Then $Q(Y)=(b^n/a)\,P(Y/b)$ is monic in $Y$ when $a\mid b^n$. The engine takes the least $b>0$ that also leaves every coefficient an integer, and $b=\lvert a\rvert$ always does. For $2y^3-y=x^4-4$ it takes $b=2$ and gets $Y^3-2Y=4x^4-16$, which the quadratic identity search settles.

A chain has at most two reductions, so a curve can be scaled and then mirrored. The engine scales only an equation that no typed method reads, and it tries that before the mirrors. It runs a method on an image only when the method takes the image and has not searched an equation with the same reading. The mirror $x\mapsto-x$ therefore costs the quadratic identity search nothing, and an equation with no image that a typed method reads costs no search at all.

Reductions run only for a claim that has no step, so they change no proof the engine found before. They can make an unproved cubic curve slower: each image is a full search. A scaled equation can also have integer solutions with $b\nmid Y$ that the original lacks. No method can refute such an image, and the claim stays unresolved. [Tests](../test_compose.py) include a solvable control for each reduction.

## A square and a cube

The [cubic search](../engine/cubic.py) tries both variable orders and scales the equation to $aw^2+b=4u^3$ with positive integers $a,b$, $u=x+r$ and $w=ky+mx+n$. The scale must be integral and $k$ is one or two.

The [Lean proof](../lean/Cubic.lean) chooses a positive minimum $P$ of a quadratic form with $3P^2\le ab$. Write $L=\lfloor\sqrt{ab/3}\rfloor$. The associated cubic form has value $F$ at the minimum.

- If $F\ne0$, then $aW^2=4P^3-bF^2$ for some integer $W$. Search tests $1\le P\le L$ and $1\le |F|\le M=\lfloor\sqrt{4L^3/b}\rfloor$.
- If $F=0$, then $P=av^2$ and $3v^2s^2=a(b-4v^3)$ for integers $v,s$. Search tests every $v$ with $av^2\le L$.

Lean checks the identity, bounds and exclusion of every square in both cases. Search stops without a proof if any check fails, $L>32$ or $LM>512$. These limits leave the original variables unbounded.

## Integrality over two half-lines

The [division search](../engine/integrality.py) reads $D(t) \mid N(t)$ or $D(t)y^j=N(t)$ from an integer hypothesis. It tries a constant bound, then polynomial division with denominators cleared. On each side of an integer cut it looks for integer $m,Q(t)$ and a sign $s$ with

$$0 < mN(t)-Q(t)D(t) < sD(t).$$

Substitution of the endpoint plus or minus a nonnegative integer makes both gaps polynomials. Positive constant terms and nonnegative remaining coefficients suffice. [Lean](../lean/Integrality.lean) checks that the proposed positive multiple is too small. A failed side leaves the claim open.

For example, if $(2t^2+3)y=(t^2+1)^2$, then $4y-(2t^2+1)=1/(2t^2+3)$ is strictly between zero and one for every signed integer $t$. The [benchmark](../benchmarks/integrality.json) contains four exclusions and three soluble controls.

```sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases benchmarks/integrality.json --out "$run/controls"
lake env python3 -BS recheck.py "$run/controls"
```

The [projection search](../engine/projection.py) factors a ternary equation as $(x-cy)Q+f(z)=0$ and tries dilation descent on the homogeneous form of $f$. It generates a [necessary bound](../lean/Projection.lean) for every signed scale and shift. The [weighted cubic search](../engine/pencil.py) supplies families on which to test exact division. The [pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#integrality-and-coverage) checks both the scope and the limitations of these tools.

## Quadratics over unbounded parameters

For $F(y)=Ay^2+By+C$, the [search](../engine/quadratic_gap.py) tries to bound a nonnegative root between adjacent points of a rational grid. For positive integral parameters it looks at leading monomials of $-C/B$ and tries the resulting ratio $P/L$ as either endpoint. Both $P$ and $L$ may grow with the parameters. The [Lean lemma](../lean/QuadraticGap.lean) checks $A,L,P>0$, $B\ge0$ and

$$L^2F((P-1)/L)<0<L^2F(P/L).$$

Monotonicity would force $P-1<Ly<P$. When $C<0$ and $A\mid B$, Vieta's formula turns any negative integer root into a positive integer root. The generator then removes the sign condition on $y$.

The normal theorem search tries up to five variables, 16 terms and degree eight, with no additional parameter cutoff. In the Python API, `plan(poly, y, axis)` also looks for a sufficient lower bound on the named growth variable. It balances negative terms against higher powers and tries single terms and pairwise sums from up to 24 candidates. After translation it pairs negative monomials with positive multiples. The generated proof checks the polynomial identities and signs. Any cutoff appears in the theorem statement. The [signed-cube pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/root_trial.py) supplies the polynomial equations and proves how their domains follow from the factorization.

The two [benchmarks](../benchmarks/quadratic_gap.json) exclude every integer $y$ in $y^2+(t^3+2)y=t^4$ and $uy^2+u(4t^3+1)y=t^4$ for positive integers $t,u$. Both equations admit solutions modulo every positive integer $m$ by taking $t=m$ and $y=0$. Three represented controls remain UNKNOWN.

```sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases benchmarks/quadratic_gap.json --out "$run/roots"
lake env python3 -BS recheck.py "$run/roots"
```

## Roots that grow with the coefficients

When the leading monomials of $AC$ and $B^2$ match, the quadratic search also tries the exact positive root of the leading equation. If rational, this gives a new grid point. The same strict inequalities must still hold. The [examples](../benchmarks/proportional.json) include $y^2+2ty=3t^2+1$ for $t>0$. The value of $(y+t)^2$ lies strictly between $(2t)^2$ and $(2t+1)^2$.

For an irrational leading root, the [spacing search](../engine/root_spacing.py) proves a different statement. Input is a JSON object mapping names to polynomials of total degree at most eight, in sorted lowercase monomials with nonzero integer coefficients. Use $y$ for the unknown, $t$ for the growing integer input and the empty monomial for a constant. For $\Delta=B^2-4AC$ of degree $2m$ in $t$, $m=1,2,3$, the leading coefficient must be a positive nonsquare integer. The sextic case also allows other integer parameters in the lower coefficients.

The search constructs $L^2\Delta=DP^2+R$ with $D$ nonsquare, $\deg_t P=m$ and $\deg_t R<m$. At a root, $z=L(2Ay+B)$ is integral. The [proof](../lean/RootSpacing.lean) bounds the distance from $\sqrt D P(t)$ to $|z|$ by $C/t$. Given $m+1$ distinct inputs, integer weights cancel all lower powers of $P$. The resulting nonzero multiple of $\sqrt D$ cannot be that close to an integer, by the difference of two integer squares.

The conclusion counts **distinct inputs**, regardless of root sign or multiplicity. For fixed parameters, at most $m$ inputs in $[T,T+H]$ can have roots when $T\ge N$ and $T>WH^{m^2}$. The output gives $N,W$ explicitly. The search keeps each existence question UNKNOWN. For example $y^2-2t^2=1$ has infinitely many solutions. Unsupported cases have no spacing theorem.

```sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases benchmarks/proportional.json --out "$run/rational"
lake env python3 -BS engine/root_spacing.py --cases benchmarks/root_spacing.json --out "$run/spacing"
lake env python3 -BS recheck.py "$run/rational"
lake env python3 -BS recheck.py "$run/spacing"
```

## Excluding isolated roots

The [root search](../engine/root_obstruction.py) starts from $A Y^2+B Y+C=0$, where $Y$ may be a power of one variable. It constructs an integer polynomial identity $Z^2-F=L(AY^2+BY+C)$. Common monomial squares can be canceled in the identity before specialization. This keeps the implication valid even at zeros of the leading coefficient.

The [Lean proof](../lean/RootObstruction.lean) checks two routes to a contradiction.

- **Variable divisors.** Every divisor $d$ of $F-r$ must satisfy $\left(\frac{r}{|d|}\right)\ne-1$ for odd $d$. Search groups coefficients by powers of each parameter and tries their primitive polynomial parts as divisors. Exact division must leave a constant $r$. If the divisor stays in one obstructing class modulo $4|r|$, no input can work. A divisor of unknown sign must pass the test for both signs. The search caps the period at 4096 and division at 40 terms.
- **Descent.** The search extracts two fourth powers by matching leading terms along each axis. After clearing denominators the required equation has the form $X^4-qV^4=cW^2$ for polynomial expressions $X,V,W$. It tries primes $q\equiv1\pmod8$ up to 1024, leading coefficient magnitudes up to 4096, and squarefree $c$. A certificate gives $b^2\equiv c\pmod q$ with Jacobi symbol $-1$ for $b$ modulo $q$. If $q\nmid W$, factoring $X^4-b^2W^2$ modulo $q$ forces the same negative symbol for $W$. Reciprocity supplies a prime dividing both $X$ and $V$. If $q\mid W$, the equation forces $q$ itself to divide both. In either case the prime's square divides $W$. Dividing yields a strictly smaller solution unless all three expressions vanish. Search must still rule out their simultaneous vanishing to prove impossibility.

The [benchmark](../benchmarks/root_obstruction.json) includes the Reichardt–Lind equation, other quartics, nonlinear substitutions, variable leading coefficients and a sixth power. For example $y^2+1=(4x^2+4v^4+3)t$ forces a square congruent to $-1$ modulo a positive integer congruent to 3 modulo 4. In the control $y^2+1=(4x+3)t$ the divisor can be negative and $(y,x,t)=(0,-1,-1)$ works.

```sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases benchmarks/root_obstruction.json --out "$run/roots"
lake env python3 -BS recheck.py "$run/roots"
```

The Python interface also produces partial results on open questions. With `engine` on `PYTHONPATH`, the following three calls return a Lean proposition and proof body. Use the existing `leanpipe.certify` pipeline with the `RootObstruction` library. The input format is the same sorted monomial dictionary as for root spacing. The named root can be any lowercase variable.

```python
import root_obstruction as roots

pell = {'yy':1, 'tt':-2, '':-1}
necessary = roots.project(pell, 'y')
progression = roots.project(pell, 'y', {'t':4})
individual = roots.exclude(pell, 'y', {'t':4})
```

Here `project` gives a necessary condition for all inputs. With an anchor it searches odd residues below 1024 and lifts one negative symbol to a class of variable moduli. For example the last two calls use $2\cdot4^2+1=33$ and the obstruction modulo 5. The progression excludes every $t$ with $d\mid t-4$ for a positive $d\equiv5\pmod{132}$. The individual search tries odd parts of parameter differences from $0,\pm1,\pm2$ and their pairwise gcds. It returns `None` when it finds no witness. The unrestricted Pell equation remains soluble.

## Partitions determined by a solution

The [partition search](../engine/exact_partition.py) takes $F(a,b,s)=0$ on $s\ge H\ge1$ and $0<a\le b$ over the integers. The CLI uses $H=1$. Each JSON entry maps a case name to a polynomial of degree at most eight. Each sorted monomial is a string of letters from `abs` with a nonzero integer coefficient. The empty string denotes the constant term.

Search tries $d=b+ua$ for $0\le u\le4$. It looks for a rewriting

$$P(s)=d(A(s,d)a^2+B(s,d)a+C(s,d))$$

and a modulus from 2 through 32 that rules out every integer zero of $P$. It searches $1\le L\le16$ for a proof of $s<Ld$ by expanding in $a-1,d-a,s-Ld$. It can first subtract $s^n-H^n$ from a signed multiple of $F$ for $n=\deg P$. The [Lean checker](../lean/ExactPartition.lean) and generated proof verify the identity and inequalities.

Every solution now has one label $(q,r)$ with $s=qd+r$, $0\le q\le L$ and $-d\le2r<d$. Since $d\mid P(r)\ne0$, each fixed $r$ leaves finitely many divisors. For each divisor pair the checker tries the permitted quotients and both signs of the quadratic formula. A vanishing quadratic coefficient keeps the cell open. The Python search and Lean both allow $a\le d$ after substitution, so a surviving candidate may need a further check of $a\le b$.

The search checks a centered interval up to `--radius` (default 32). A stored radius of $-1$ means even zero remains open. For constant $P$, $2|r|\le d\le|P|$ can close the full problem. Otherwise the proof records coverage and any verified exclusion. The original problem stays UNKNOWN in `obligations.json`.

The [examples](../benchmarks/exact_partition.json) prove that $(a+b)(s^2-13a^2)=53$ and $b(s^4+2as^2-6a^2)=35$ are impossible on this domain. Replacing the right sides with 9 and 18 preserves the solutions $(a,b,s)=(1,2,4)$ and $(1,1,2)$ respectively.

```sh
run=$(mktemp -d)
lake env python3 -BS engine/exact_partition.py --cases benchmarks/exact_partition.json --out "$run/partition"
lake env python3 -BS recheck.py "$run/partition"
```

## Proving coverage

The [family checker](../engine/family_cover.py) accepts a JSON object mapping names to lists of triples. Each triple `[a,b,c]` represents $aj^2+bj+c$ for all natural $j$, including zero. Coefficients are natural numbers. The target is the entire set of natural numbers. The application must justify any reduction to that target.

| Result in inputs.json | Meaning |
|---|---|
| `COVERED` | Every natural number occurs. |
| `MISSING_POINT` | The indicated natural number occurs in no branch. |
| `INFINITE_MISSES` | The indicated residue class contains arbitrarily large missed values. |
| `UNKNOWN` | Search exceeded the period limit of 512 or the limit of 128 initial values. |

The checker finds a common period for linear progressions and looks for a starting point in every residue class. A [Lean proof](../lean/FamilyCover.lean) checks that the witness for a class can advance by that period. It checks every earlier value separately. For example, $2j+2$, $4j+3$ and $4j+5$ cover everything from 2 onward. Adding $j^2$ supplies 0 and 1. Adding only the constant 0 leaves 1 uncovered.

If the linear progressions miss a residue class, a finite collection of quadratics and constants cannot fill it. Beyond a threshold each quadratic has at most one value in a block of a chosen length. Start with a sufficiently long block and retain an empty half for each successive family. The final block contains a missed value with the required residue. An audit proof certifies exactly the proposition in its statement. A coverage proof can be combined with exclusions via `Adynatos.FamilyCover.close`.

The [theorem search](../engine/power_cover.py) uses the same partition lemma to try both signs of $x$ in $ay^n=F(x)$. It searches for a polynomial gap on each shifted half-line and checks every earlier value between adjacent powers or by sign. The search tries shifts $0,1,3,\ldots,63$ for univariate polynomials of degree at least $2n$ within the existing degree-eight limit. A missing branch prevents an unconditional conclusion. The [examples](../benchmarks/power_cover.json) cover square, cube and fourth-power equations with no solution despite individual witnesses modulo every integer from 2 to 256.

```sh
run=$(mktemp -d)
lake env python3 -BS engine/family_cover.py --cases benchmarks/family_cover.json --out "$run/families"
lake env python3 -BS recheck.py "$run/families"
lake env python3 -BS theorems.py --cases benchmarks/power_cover.json --out "$run/signed"
lake env python3 -BS recheck.py "$run/signed"
```

## Finding intermediate arguments

Adynatos can work backward from a denied conclusion. It matches a theorem to that conclusion, fills its available premises and tries to derive a missing premise from the current facts. For example, given `a ≡ b [ZMOD m]` and a denial of `m ∣ b^n-a^n`, the target fixes the exponent. The search derives the congruence of the two powers and then the divisibility. This two-step search uses up to 600 attempts per round and runs only when a further round is available.

If a premise is still missing, the next forward search favors rules whose conclusions match it in the theorem index. The engine also uses known equalities to rewrite facts, keeping the original facts and Lean proofs of the rewrites. These deductions share the existing limit of 64 new facts per round.

For integer equalities, the engine looks for a modulus from 2 through 16 for which the sides have disjoint possible residues. It handles addition, subtraction, multiplication, negation and powers with literal exponents through 32. It treats unsupported terms and subexpressions beyond depth 16 as arbitrary integers.

The first pass lets occurrences vary independently. If it finds no contradiction and a term repeats, a second pass assigns the same residue to identical terms on both sides. For example, `x^2 + x = 1` fails for both values of `x` modulo 2. The search skips moduli requiring more than 256 joint assignments. The [Lean checker](../lean/AdynatosResidues.lean) verifies that every possible assignment is covered. These checks also apply to derived equalities.

The [live tests](../test_discovery.py) run both checkers when the toolchain is installed. They cover the earlier missed cases, set images, composite expressions, false claims and an invalid certificate.

## Compare proof coverage

Run `lake env python3 -BS benchmark.py --out comparison` with a fresh directory. It saves Adynatos proofs under `proofs/` and lists solved cases and cases solved by only one configuration in `comparison.json`.

The [held-out set](../benchmarks/holdout.json) was fixed before these search changes. It contains 16 claims and four false controls, separate from the development examples. On Lean 4.37.0 the cooperative search proved all 16 at depth three, up from 14 on `2cc67e5` and 12 on `136c8a7`. Lean and Nanoda verified all 16 proofs. With the same imports and a limit of one million heartbeats per example, `grind` proved 8, `grind +suggestions` proved 11 and `aesop` proved 5. All four configurations left the controls unsolved.

Only Adynatos proved `fourth`, `mixed`, `offset`, `power_factor` and `right_inverse`. The integrated Grind step added `odd_cube` and `list_member`. This small comparison measures coverage on these examples. It provides no speed or general success estimate.

## Structured arithmetic problems

[`engine/prove.py`](../engine/prove.py) also accepts structured arithmetic problems such as [balances.json](../balances.json). This interface uses problem-specific certificates. Its inputs and result names differ from those of `theorems.py`.

For a preliminary check using only Python, generate the certificates and run the [separate verifier](../engine/check.py).

```sh
run=$(mktemp -d)
python3 -BS engine/prove.py balances.json "$run/results.json"
python3 -BS engine/check.py balances.json "$run/results.json"
```

For formal evidence, request Lean proofs and Nanoda verification together. Only cases with a verified exclusion appear as `IMPOSSIBLE`. Unresolved cases remain `UNKNOWN`.

```sh
run=$(mktemp -d)
lake env python3 -BS engine/prove.py balances.json "$run/report.json" --lean "$run/formal" --nanoda
lake env python3 -BS recheck.py "$run/formal"
```

## Verify or rebuild

[`recheck.py`](../recheck.py) verifies the file hashes and replays a saved export in Nanoda without running Lean or the search. Pass the directory. The inventory has its own replay command. For theorem search, it also requires `inputs.json` and `audit.json` to state the same claims.

Two saved proofs ship with this repository: [a theorem search](../examples/lemmas) and [a structured run](../examples/structured).

```sh
lake env python3 -BS recheck.py examples/lemmas
lake env python3 -BS recheck.py examples/structured
```

The evidence behind the results on this page, including the inventory of every catalogue rule, is in [Adynatos-research](https://github.com/Porismo/Adynatos-research). To check it, clone that repository beside this one:

```sh
git clone --depth 1 https://github.com/Porismo/Adynatos-research.git ../Adynatos-research
lake env python3 -BS recheck.py ../Adynatos-research/one_round
lake env python3 -BS recheck.py ../Adynatos-research/theorem_evidence
lake env python3 -BS recheck.py ../Adynatos-research/counterexamples
lake env python3 -BS catalogue.py --replay ../Adynatos-research/inventory
```

A replay alone does not show that the export proves the statements in `audit.json`. Add `--rebuild` to compile the saved Lean sources in a fresh directory. Their export must equal the saved one byte for byte. Lean must then accept each recorded statement, written out as in `audit.json`, as proved by its root theorem. Every committed proof directory passes this check.

```sh
lake env python3 -BS recheck.py --rebuild examples/lemmas
```

Replay refuses any compiled module whose log reports `sorry` or whose code uses native evaluation, such as `native_decide`. The roots must also depend only on the three standard axioms.

To rebuild the inventory from the Lean sources, choose a fresh destination.

```sh
new=$(mktemp -d)
lake env python3 -BS catalogue.py --build "$new/inventory"
```

For a custom toolchain, an optional untracked `local.json` can supply `bin` (the directory of the toolchain executables) and `LEAN_PATH` (the search path for Lean modules, including mathlib and its dependencies). Omit this file when using the Lake environment above.

## Development results

**The original development run** produced 7 proofs in one round and 20 with up to three rounds on the same 20 development examples. All four false claims stayed UNKNOWN in both runs. [Lean and Nanoda verified counterexamples to all four](https://github.com/Porismo/Adynatos-research/blob/main/counterexamples/Claims.lean) separately. The examples were selected to develop the engine and measure chaining. They give no estimate of success on unseen research problems.

[All 20 standalone proofs](https://github.com/Porismo/Adynatos-research/blob/main/theorem_evidence/Claims.lean) · [Proof paths](https://github.com/Porismo/Adynatos-research/blob/main/theorem_evidence/audit.json) · [One-round run](https://github.com/Porismo/Adynatos-research/blob/main/one_round/audit.json) · [Catalogue summary](https://github.com/Porismo/Adynatos-research/blob/main/inventory/audit.json)

## Coverage

| What was measured | Count |
|---|---:|
| Public, non-internal mathlib theorems in the pinned imports | 29,446 |
| Eligible theorem names across 473 modules | 15,627 |
| Checked directions, using each equivalence twice | 21,492 |
| Distinct sources with a concrete premise for forward search | 14,444 |
| Two-rule proofs in the bounded composition test | 17,849 |
| Distinct ordered pairs of theorem names | 16,412 |
| Distinct theorem names appearing on either side | 13,951 |
| Theorem names used in the 20 practical proofs | 27 |

The selection covers 11,109 theorems with an explicit proposition hypothesis and 5,865 with an outer equivalence. There are 1,347 in both groups. The [machine-readable catalogue](https://github.com/Porismo/Adynatos-research/blob/main/inventory/catalogue.json) lists each direction, source module, premise count, proof name and any successful link. Directions 0, 1 and 2 mean implication, forward equivalence and reverse equivalence. A follow value indexes the next rule from zero.

The first check constructs and certifies a contradiction for each rule given its premises and a denial of its conclusion. The composition test uses a first theorem with arbitrary parameters and passes its conclusion to a different theorem with one explicit proof premise. The search tries up to 64 candidates per direction and records the first qualifying match. It filters out repeated conclusions, returns to a premise, bare proposition patterns and several trivial transformations. A total of 1,676 names lacked a recorded combination in this test. Others may be reachable with a different search.

**The counts include changes of representation.** The three most frequent second theorems account for 5,182 combinations. Excluding them leaves 12,667 combinations involving 10,286 names. The 39,341 inventory proofs establish that the generated rules and compositions type-check. Their mathematical usefulness depends on the goal. Nanoda checked all 83,449 declarations in the export, including dependencies.

## Sum of three cubes

The [three-cubes pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md) applies the engine to seven targets. For each target and every finite list of positive moduli, a single triple satisfies all the congruences simultaneously. That triple may depend on the list. The pilot leaves all seven unrestricted equations unresolved. See also the [earlier additive constraints](https://github.com/Porismo/Adynatos-research/blob/main/docs/additive-factorization.md) and [their derivation](https://github.com/Porismo/Adynatos-research/blob/main/docs/additive-proof.md).
