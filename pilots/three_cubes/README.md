# Adynatos · Seven sums of three signed cubes

**No unrestricted case was settled.** The theorem search returned UNKNOWN for 114, 390, 627, 633, 732, 921 and 975 in both formulations. The list agrees with [Booker and Sutherland](https://arxiv.org/abs/2007.01209) and the [current summary of the problem](https://en.wikipedia.org/wiki/Sums_of_three_cubes).

**The verified result rules out one method of proving impossibility.** For each target and every finite list of positive moduli, a single integer triple passes all those congruences simultaneously. Its three absolute values can exceed any prescribed bound. The triple can depend on the list. There is no claim of an exact integer solution.

## Updated search

The [new regression test](../../test_discovery.py) runs the original controls and auxiliary statements again. Adynatos now finds modulus 9 for 4 and 5, leaves the three representable controls UNKNOWN, and proves all six auxiliary statements, including the missing power-divisibility argument. The original evidence below is preserved as the baseline.

## Original search

The unchanged 15,627-theorem engine ran with its default limit of three rounds. The inputs place no size bound on the integer variables.

| Test | Result |
|---|---|
| [Original equations](original/audit.json) | 7 UNKNOWN |
| [Equivalent product equations](exact/audit.json) | 7 UNKNOWN |
| [Direct controls](controls/audit.json) | 5 UNKNOWN, including two known impossibilities |
| [Auxiliary theorem search](links/audit.json) | 5 proofs from 6 requests |
| [Combined verification](verified/Claims.lean) | 7 simultaneous modular results and 5 control results |

The direct tactic missed the familiar modulo 9 obstruction for 4 and 5. A separate Lean argument ruled out both. Explicit integer triples established that 3, 6 and 42 are representable. This distinction matters because a search failure alone gives no evidence about the truth of the claim. Lean and Nanoda verified the auxiliary proofs and the combined results. They did not certify any UNKNOWN verdict as a theorem.

## Why the modular result holds

For each target write $k=3n$. Given a solution, its sum $S=x+y+z$ is divisible by 3 since each integer cube equals its base modulo 3. With $t=S/3$, $a=x-S$ and $b=y-S$, define

$$F(t,a,b)=9t^3-ab(a+b+6t).$$

Then $x=3t+a$, $y=3t+b$, $z=-(3t+a+b)$ and the sum of their cubes is exactly $3F$. Thus the integer equation is equivalent to $F=n$. The order of the first two bases does not affect the identity.

The [witness search](find.py) found two rational points for each target, with relatively prime denominators. Each row of [points.json](points.json) contains $[d,x,y,z,t,a,b]$, where the numerators satisfy $x^3+y^3+z^3=kd^3$ and $F(t,a,b)=nd^3$.

| Target | Denominators |
|---:|:---|
| 114 | 3 and 22 |
| 390 | 4 and 21 |
| 627 | 2 and 3 |
| 633 | 3 and 4 |
| 732 | 3 and 10 |
| 921 | 3 and 5 |
| 975 | 3 and 4 |

For example, the two representations of 114 have numerators $(19,-36,35)$ and $(56,-139,155)$. For any prime power, at least one of the two denominators is invertible. Use that point for the prime power, then combine the coordinates by the Chinese remainder theorem. Applying the construction to the product of the requested moduli gives one common witness. The proof permits arbitrarily large positive representatives $L<t<a<b$, preserving the exact additive relation between the bases and satisfying both equations modulo every requested modulus.

[LocalForms.lean](verified/LocalForms.lean) contains the general argument for homogeneous ternary forms that preserve congruences. [CubesTrial.lean](verified/CubesTrial.lean) applies it here. The proof uses an explicit decomposition of the modulus. Adynatos found and chained the [five intermediate proofs](verified/Links.lean) used for coprimality and transferring congruences. The final [audit](verified/audit.json) covers 3,475 declarations.

The conclusion concerns checking these equations modulo fixed integers. It leaves open global arguments, including those that choose a divisor based on a hypothetical solution or use additional integer constraints.

## Reproduce

[demo.json](demo.json) gives one triple per target that passes every modulus from 2 through 1,000, with every base larger than $10^{17}$ in absolute value. None satisfies the exact equation. Regenerate the examples with Python 3.10 or later using `python3 -BS witness.py`.

The included engine uses Lean 4.37.0, mathlib pinned in [lakefile.toml](../../lakefile.toml), leanexport 3.1.0 and nanoda_bin 0.4.31. Use the binaries on PATH and mathlib on LEAN_PATH, or the project’s local toolchain configuration. From this directory run

```sh
python3 -BS ../../recheck.py links
python3 -BS ../../recheck.py verified
python3 -BS certify.py ../.. rebuilt
python3 -BS ../../theorems.py --cases original/inputs.json --out new_original
python3 -BS ../../theorems.py --cases exact/inputs.json --out new_exact
python3 -BS ../../theorems.py --cases controls/inputs.json --out new_controls
python3 -BS ../../theorems.py --cases links/inputs.json --out new_links
```

The searches use trusted Lean source. The build commands require fresh output directories. The two replay commands use saved proof exports and Nanoda without rerunning the searches.
