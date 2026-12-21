# Gödel

**All seven integer equations remain open in this experiment.** This module proves limitations of two specified methods. It makes no claim of independence from any axiom system. Adynatos does not yet select search methods using these proofs.

## When a proof method cannot work

[Coherent.lean](Coherent.lean) describes a test at every positive modulus. A model supplies a representative at each level. The observed coordinates must agree on reduction to every divisor. If one input can pass each finite prefix of tests and the coordinate set is finite, `coherent` proves that a model exists. This uses classical choice.

The calculus can read a test, reduce residues, apply any pointwise implication from two facts and collect countably many established facts. Every rule preserves truth on a model. A model therefore certifies that these premises and rules cannot derive a contradiction. Adding new premises requires a new check. The lemma `reuse` requires proof that the same model satisfies the new tests.

## When a method must withhold acceptance

A family *lifts* if one fixed input agrees with its observed residues at every level. [Observer.lean](Observer.lean) models an arbitrary state machine whose only input from a family is residues at positive moduli of its choice. It can branch on previous answers and can run forever.

Suppose every finite observation of every compatible family can be matched by a compatible family without a lift. Then any sound method in this class must **never accept** a family as liftable, even if it is allowed to miss some lifts. Each accepting run uses only finitely many moduli. A matching family without a lift would follow that same run.

Consequently, a method accepting exactly the liftable families exists if and only if there are no liftable families. In that case constant rejection works. The equivalence provides no procedure for deciding which case holds. It leaves methods using exact integer witnesses or additional information available.

## Signed cubes

For each of 114, 390, 627, 633, 732, 921 and 975 the [earlier pilot](../../pilots/three_cubes/README.md) supplies simultaneous solutions to finite lists of congruences. [Cases](Cases.lean) obtains a compatible family with representatives satisfying $m<y<x<-z$ at each modulus $m$. [Scope](Scope.lean) proves that a liftable family for the plain congruences exists exactly when the equation has an integer solution.

[Density](Density.lean) shows that every finite observation of a compatible family admits a matching family without a lift. For 114, use the rational point $(19,-36,35)/3$. Keep the observed family's residues at primes dividing 3 or any queried modulus. Use the rational point at all other primes. The Chinese remainder theorem and compactness give compatible answers. An integer lift would force $3x=19$ modulo unboundedly many moduli, hence over the integers. This construction presupposes a compatible starting family. A single isolated residue need not extend.

| Control | Checked result |
|---|---|
| 3 and 6 | Integer solutions exist and residue queries still cannot recognize liftable families. |
| 4 | The calculus refutes the equation modulo 9. |
| $(t^2+2)y=t^4+2t^2+1$ | A compatible family exists. Exact division would require $0<y-t^2<1$. The engine generates the contradiction and the proof checks that constant rejection works. |

## Reproduce

After [setup](../../README.md#install), run from the repository root. Fetch the extra mathlib modules once if needed.

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Basic Mathlib.Data.Fintype.Pi Mathlib.Data.Nat.Factorial.Basic
run=$(mktemp -d)
lake env python3 -BS research/godel/replay.py --out "$run/godel"
lake env python3 -BS recheck.py "$run/godel"
```

Expect 11 checked theorems in `audit.json` and seven original goals marked `UNKNOWN` in `obligations.json`. The two generic modules import no pilot data. The [replay script](replay.py) connects them to the pilot and generates the exact division proof from the control polynomial.
