# Finding a contradiction from two equal norms

The input to [search](../../engine/paired_forms.py) is a polynomial and a list of arithmetic laws. No case identifier, known solution, proof of a target equation or supplied change of variables is an input. [The registry](../../norm_laws.py) supplies two proved laws, one for each pair of cubic orders with radicands $(2,10)$ and $(6,2)$. The field arithmetic behind these laws was developed with human guidance. The reduction of an individual equation is automatic.

## What a law says

Write $N_d$ for the norm in $\mathbb Z[T]/(T^3-d)$ in the power basis. A [law](../../lean/PairLaw.lean) applies to **any** two triples with equal signed norm $n$. If $n$ is nonzero and coprime to a fixed $h$, and the first adjugate is primitive, a specified function of the two reduced triples must vanish modulo 3.

[PairTen](PairTen.lean) proves this with $h=15$ and reads modulo 15. [PairSix](PairSix.lean) uses $h=3$ and reads modulo 9. Both depend on number field arguments, including coverage of the ideal classes. The search loads only the transitive imports of the requested laws. The previous application proofs and their substitutions are separate files. The Python versions of the characters only predict useful reductions. Lean evaluates the actual functions in the final proof.

## What search discovers

1. Divide out the common coefficient content of a four-term diagonal cubic. Try each variable with the constant and both orders of the other variables. In each pair, look for a coefficient ratio $r^3 d^j$ with rational $r$ and $j$ equal to 1 or 2. This suggests two columns related by multiplication by $rT^j$.
2. Infer necessary coordinate progressions from small residue tables. Lean proves every restriction from the original equation. The unrestricted progression is also available.
3. On those progressions, search for integral affine triples $A,B$ and a positive scale $s$ for which the primitive polynomial equals $s(N_d(A)-N_e(B))$. Divisibility of each column and offset is tested before use. Lean checks the polynomial identity over all integers.
4. Search the [integer image](../../engine/affine_image.py) of a coefficient matrix for a polynomial combination of the entries of $\operatorname{adj}(A)$ equal to one. This proves primitivity at every prime. A second identity $u N_d(A)+vh=1$ implies coprimality and nonvanishing since $h>1$.
5. Check every residue triple satisfying equality of the two reduced norms. If the readout never vanishes there, the law contradicts the existence of the original solution. The identity of the **integer** norms was essential to applying the law.

For Cassels–Guy, search uses $x,z\equiv -1\pmod 3$ and odd $y$. Its scale is 3. The [earlier derivation](cassels.md) used scale 15. The coefficients of the multipliers are searched through absolute value 18, the scale through 48 and the adjugate multipliers through degree two. These limits affect discovery alone. The unknown integers in the theorem are unbounded. Failure to find a map gives UNKNOWN.

A related perspective appears in [Дрозд, «О представлениях кубических Z-колец», §1](https://www.mathnet.ru/links/0115a41876df2e12163e4dd3408eee8d/dan33043.pdf#page=1) and [Bhargava, §2.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n2-p09.pdf#page=4). The correspondence between cubic rings and binary cubic forms makes changes of integral coordinates important. Here we search inside fixed orders and separately prove integrality on the required progressions. The correspondence alone supplies no exclusion.

## Transfer checks

The [second input file](holdout.json) keeps every trial. The names beginning with `blind` are opaque identifiers. This is a within-family check, without independent blinding. The following ranges exclude the development coefficients.

| Family | Coefficients tried | Excluded |
| --- | --- | --- |
| $125x^3+5qy^3+4qz^3=2$ | All primes $278\le q\le501$ congruent to 8 modulo 9 | 431 |
| $ax^3+9y^3+2az^3=12$ | All $23\le a\le181$ congruent to 5 modulo 18 with $5\nmid a$ | 23, 41, 59, 131, 149 |

All twelve pass **every finite list of positive moduli**. [Independent validation](validate.py) moves the third term to the left, takes $(x,y,z)=(w,u,v)$ and proves simultaneous congruence solvability. The proof uses prime-power lifting and the Chinese remainder theorem. It also checks the two represented controls. The three equivalent rewrites of earlier inputs are counted separately from coefficient changes.

A further check froze the source before choosing one prime per law. Concatenate the bytes of `engine/paired_forms.py`, `norm_laws.py`, `lean/PairLaw.lean` and `theorems.py` in that order. The SHA-256 digest was `0afde140a638b24d9ea6b236aac8a21e9787f311f2a26ec5e977fbde443d19ee`. Use the integer digest modulo the length of each ascending prime list as a zero-based index. The lists used $502\le q\le850$ with $q\equiv8\pmod9$ and $182\le a\le400$ with $a\equiv5\pmod{18}$. Both [selected inputs](frozen.json), $q=809$ and $a=347$, returned UNKNOWN. We retained both without replacing them or tuning the bounds. None of these comparisons establishes completeness or solves an unweighted sum of three cubes.
