# Adynatos additive factorization

What one extra equation says about sums of three cubes. The [proof](additive-proof.md) is a page of its own.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

**All seven unrestricted problems remain open in this run.** The previous calculation left an infinite family of numerical candidates for each target. We eliminated that entire family for five targets. For the other two, we proved that two specific large divisors must each split across the three factors. The proofs also give a restriction on large divisors for every signed total.

Write $S=x+y+z$ for the **signed** total. The family from the previous test has $S=k(2j)^2$ for positive integers $j$. Every integer triple of cubes is allowed in the full problem. This family covers only some positive totals.

| Target $k$ | Result for $S=k(2j)^2$ | Other or additional signed totals proved impossible |
|---:|:---|:---|
| 114 | Requires $3\mid j$ and $7\nmid j$, plus the factor restrictions | 234, 4104 |
| 390 | Excluded for every $j$ | 312 |
| 627 | Excluded for every $j$ | 423 |
| 633 | Excluded for every $j$ | 267 |
| 732 | Requires $j\bmod 9\in\{1,4,5,8\}$, plus the factor restrictions | 552, 2928 |
| 921 | Excluded for every $j$ | 237 |
| 975 | Excluded for every $j$ | 489 |

Each of the nine fixed totals has a residue witness for every individual modulus from 2 through 256. The exact test rules them out without a search bound on $x,y,z$. For instance 114 with total 4104 forces the prime 24623 into at least one factor. The additive equality leaves just eight possible multiples to check, and none works.

To settle a target it remains necessary to rule out every solution of the exact signed equation

$$ab(a+b+6t)=9t^3-k/3,\qquad a,b,t\in\mathbb Z,$$

or to produce an actual solution. The reduction and its converse were checked in Lean. [The additive proof](additive-proof.md) gives the proof, the new bound and the limitations.

## What was verified

| Batch | Named results | Declarations checked by Nanoda |
|:---|---:|---:|
| [Seven target proofs](../evidence/audit.json) | 7 | 5,827 |
| [Individual total exclusions](../total_evidence/audit.json) | 9 | 4,965 |
| [Unrelated controls](../control_evidence/audit.json) | 5 | 4,751 |

[Open obligations](../evidence/obligations.json) distinguishes the original problem from the restricted family. [Case0](../evidence/Case0.lean) and [Case4](../evidence/Case4.lean) contain the statements for 114 and 732. [The direct proof for 4104](../total_evidence/Case1.lean) shows the original variables. The saved modular examples were checked with exact Python arithmetic and are separate from the formal exclusions.

The general solver takes polynomial families through the new balance rule and positive product assignments through the assignment rule. See [balances.json](../balances.json) for examples. The three-cubes substitutions, family and thresholds are application inputs and proof templates. No pilot target is baked into the general engine. The run used local computation, Lean and Nanoda without an external model.

The new rules proved three unrelated polynomial families and two divisor assignments impossible. Three controls with actual witnesses stayed open. All 14 regression tests passed, including 3,000 constructed instances of the new rules, 1,000 inverse transformations and five deliberately altered certificates. Lean also rejected a shortened list of cases for total 4104.

## Replay

From the package directory, recheck all three saved exports using Python and Nanoda.

```sh
python3 -BS recheck.py
python3 -BS recheck.py total_evidence
python3 -BS recheck.py control_evidence
```

To generate fresh proofs, choose new or empty output directories.

```sh
python3 -BS additive.py --out replay_additive
python3 -BS examples.py --evidence replay_additive --out replay_examples
python3 -BS engine/prove.py balances.json results.json --lean replay_controls --nanoda
python3 -BS -m unittest test_additive test_products test_gaps
```

The application generator is for targets satisfying its proved hypotheses. Unsupported inputs can fail proof generation. A failed check aborts publication. The general solver returns UNKNOWN on searches that do not yield a proof.

The tests used Lean 4.37.0, mathlib pinned in lakefile.toml, leanexport 3.1.0 and nanoda_bin 0.4.31. Python 3.10+ requires no external packages. An optional, untracked `local.json` can point at the local toolchain. For a rebuild set PATH for the binaries and LEAN_PATH for mathlib, or use a matching Lake environment. Admitted proofs and native decision axioms are excluded. Both checkers allow only propositional extensionality, classical choice and quotient soundness.
