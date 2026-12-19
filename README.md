# Adynatos · Reusing theorems to prove impossibility

Adynatos converts each implication into a way to refute inconsistent hypotheses. If a theorem proves B from A, then evidence for A and a denial of B give a contradiction. An equivalence supplies both directions. All original hypotheses, parameters and typeclass requirements stay in the proof.

**The original development run** produced 7 proofs in one round and 20 with up to three rounds on the same 20 development examples. All four false claims stayed UNKNOWN in both runs. [Lean and Nanoda verified counterexamples to all four](counterexamples/Claims.lean) separately. The examples were selected to develop the engine and measure chaining. They give no estimate of success on unseen research problems.

For example, the engine combined `Even.add` with `Nat.not_even_iff_odd.mpr` to refute the claim that two even natural numbers can have an odd sum. This is the proof it emitted, with the variables renamed for clarity.

```lean
example : ∀ a b : ℕ, Even a → Even b → Odd (a+b) → False :=
  fun _ _ ha hb oddSum => Nat.not_even_iff_odd.mpr oddSum (Even.add ha hb)
```

[All 20 standalone proofs](theorem_evidence/Claims.lean) · [Proof paths](theorem_evidence/audit.json) · [One-round run](one_round/audit.json) · [Catalogue summary](inventory/audit.json)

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

The selection covers 11,109 theorems with an explicit proposition hypothesis and 5,865 with an outer equivalence. There are 1,347 in both groups. The [machine-readable catalogue](inventory/catalogue.json) lists each direction, source module, premise count, proof name and any successful link. Directions 0, 1 and 2 mean implication, forward equivalence and reverse equivalence. A follow value indexes the next rule from zero.

The first check constructs and certifies a contradiction for each rule given its premises and a denial of its conclusion. The composition test uses a first theorem with arbitrary parameters and passes its conclusion to a different theorem with one explicit proof premise. The search tries up to 64 candidates per direction and records the first qualifying match. It filters out repeated conclusions, returns to a premise, bare proposition patterns and several trivial transformations. A total of 1,676 names lacked a recorded combination in this test. Others may be reachable with a different search.

**The counts include changes of representation.** The three most frequent second theorems account for 5,182 combinations. Excluding them leaves 12,667 combinations involving 10,286 names. The 39,341 inventory proofs establish that the generated rules and compositions type-check. Their mathematical usefulness depends on the goal. Nanoda checked all 83,449 declarations in the export, including dependencies.

## Finding intermediate arguments

Adynatos can work backward from a denied conclusion. It matches a theorem to that conclusion, fills its available premises and tries to derive a missing premise from the current facts. For example, given `a ≡ b [ZMOD m]` and a denial of `m ∣ b^n-a^n`, the target fixes the exponent. The search derives the congruence of the two powers and then the divisibility. This two-step search uses up to 600 attempts per round and runs only when a further round is available.

If a premise is still missing, the next forward search favors rules whose conclusions match it in the theorem index. The engine also uses known equalities to rewrite facts, keeping the original facts and Lean proofs of the rewrites. These deductions share the existing limit of 64 new facts per round.

For integer equalities, the engine looks for a modulus from 2 through 16 for which the sides have disjoint possible residues. It handles addition, subtraction, multiplication, negation and powers with literal exponents through 32. It treats unsupported terms and subexpressions beyond depth 16 as arbitrary integers.

The first pass lets occurrences vary independently. If it finds no contradiction and a term repeats, a second pass assigns the same residue to identical terms on both sides. For example, `x^2 + x = 1` fails for both values of `x` modulo 2. The search skips moduli requiring more than 256 joint assignments. The [Lean checker](Residues.lean) verifies that every possible assignment is covered. These checks also apply to derived equalities.

The [live tests](test_discovery.py) run both checkers when the toolchain is installed. They cover the earlier missed cases, set images, composite expressions, false claims and an invalid certificate.

## Use it

From this directory, supply trusted local Lean propositions as a JSON object following [theorem_cases.json](theorem_cases.json). The input is Lean source and is elaborated as code. No model or network call is involved. Choose fresh output directories.

```sh
python3 -BS theorems.py --cases theorem_cases.json --depth 3 --out new_run
python3 -BS recheck.py new_run
```

Each successful claim is emitted in `Claims.lean`. The exporter first tries ordinary Lean proof terms. If the printed expressions do not elaborate independently, it can replay the tactic from the supplied local Lean sources. Both forms must pass Lean and Nanoda. All 20 saved proofs are ordinary terms using mathlib alone. UNKNOWN means the search failed to find a proof within its limits.

For direct use from Lean, compile `Catalogue.lean`, `Residues.lean`, `Forward.lean` and `AdynatosRules.lean` in order in a clean directory on LEAN_PATH, then use the tactic.

```lean
import AdynatosRules
set_option maxHeartbeats 0 in
example (n : ℕ) (h : n.Prime) (denied : ¬ n.sqrt < n) : False := by
  adynatos 2
```

The tactic searches for a contradiction in the local hypotheses. It unifies typed expressions, fills other premises from available facts, checks closed decidable side conditions and feeds consequences into later rounds. It tries general patterns against the initial goal and limits further expansion to premises with a fixed head. Each round permits up to 1,800 targeted attempts, 12 candidate goals per match and 64 new facts. Each forward step tries up to 100 supported matches per fact. Rounds count successive layers, so a proof can use several independent results from the same layer. The engine is incomplete. Its rules contain no reference to the pilot problems or their answers.

## Compare proof coverage

Run `python3 -BS benchmark.py --out comparison` with a fresh directory. It saves Adynatos proofs under `proofs/` and lists solved cases and cases solved by only one configuration in `comparison.json`.

The [held-out set](benchmarks/holdout.json) was fixed before these search changes. It contains 16 claims and four false controls, separate from the development examples. On Lean 4.37.0, Adynatos at depth three proved 14, up from 12 on `136c8a7`. The two additions were `offset` and `mixed`. Lean and Nanoda verified all 14 proofs. With the same imports and a limit of one million heartbeats per example, `grind` proved 8, `grind +suggestions` proved 11 and `aesop` proved 5. All four configurations left the controls unsolved.

Only Adynatos proved `fourth`, `mixed`, `offset`, `power_factor` and `right_inverse`. Both versions of `grind` solved the two cases Adynatos missed, `odd_cube` and `list_member`. This small comparison measures coverage on these examples. It provides no speed or general success estimate.

## Verify or rebuild

```sh
python3 -BS catalogue.py
python3 -BS recheck.py one_round
python3 -BS recheck.py theorem_evidence
python3 -BS recheck.py counterexamples
python3 -BS -m unittest discover
python3 -BS catalogue.py --build new_inventory
```

The first four commands replay the saved exports with Nanoda. The last rebuilds the catalogue from Lean. An optional, untracked `local.json` can set machine-specific tool paths. Use Lean 4.37.0, mathlib at the revision in [lakefile.toml](lakefile.toml), leanexport 3.1.0, nanoda_bin 0.4.31 and Python 3.10 or later. Set PATH and LEAN_PATH for the local binaries and mathlib, or use a matching Lake environment. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

The [three-cubes pilot](pilots/three_cubes/README.md) applies the engine to seven open cases. A verified proof shows that each case passes every finite set of fixed modular tests on the equations. All seven unrestricted cases remain open. See also the [earlier additive constraints](Additive.md).
