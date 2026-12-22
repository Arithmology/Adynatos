# Gödel · What the projected characters cannot detect

The integer equation $125x^3+355y^3+284z^3=2$ remains undecided. [The certificate](shadows.py) concerns a specific loss of information in the [norm reduction](compatibility.md).

Write $\alpha^3=2$ and $\beta^3=10$. The reduction uses

$$X=5x-\alpha,\qquad Y=(9-2\beta^2)((4z+5y)+(2z+2y)\beta+(z+y)\beta^2).$$

An original point forces $y\equiv2$ and $z\equiv1$ modulo 3. It also gives an **admissible pair**. Here that means two integral coefficient triples in the indicated orders with the same nonzero norm prime to 15, with primitive adjugate on the first side.

## What survives the projection

For **every** $x,y,z$ with those two residue conditions, an admissible pair $(A,B)$ exists with $A\equiv X$ modulo 5 and $B\equiv Y$ modulo 9. There are nine residue pairs. [The search](../../engine/norm_shadow.py) finds small representatives by matching signed norms. A Bézout identity for the first adjugate certifies primitivity at every prime. [Lean checks](../../lean/NormShadow.lean) each row and [separately verifies](ProjectionLimit.lean) that the generated table covers the whole image. Removing one row breaks this proof.

It follows that any predicate of these two residues which holds for all admissible pairs also holds for every one of those projected inputs. The witnesses can discard the exact shape of the triples. For instance, the two nonconstant coefficients inside the second parenthesis must be in the ratio expressed by $v_1=2v_2$. Admissibility alone does not impose that equality.

## Why extra digits do not help these characters

[CharacterPrecision.lean](../../lean/CharacterPrecision.lean) applies to any pure cubic order and any prime $p$. Let a function to $\mathbb Z/3$ be additive under multiplication on **all** elements whose norms are prime to $p$. Suppose its values there are determined by residues modulo some fixed $p^n$. It then needs only one digit for $p\ne3$ or two digits for $p=3$.

To drop a digit, write $x=y+p^k v$ and choose $z=y+uv$ with $3u\equiv p^k\bmod p^{k+1}$. Away from 3 take $u$ equal to $p^k$ times an inverse of 3 modulo $p$. At 3 take $u=3^{k-1}$ for $k\ge2$. Then $z$ remains a local unit and $z^3\equiv xy^2\bmod p^{k+1}$. The character of a cube is zero. Additivity forces the values of $x$ and $y$ to agree. Repetition proves the precision bound.

Consequently any relation on such a character at 5 on the first side and one at 3 on the second, valid on all admissible pairs, passes every projected input above. The theorem leaves room for methods using exact coordinate constraints, other primes, or other invariants. It says nothing about independence from an axiom system.

The [replay](README.md) exports five roots. Check.projectedImage proves coverage. Check.projectedTests concerns arbitrary predicates at fixed precision. Check.tamePrecision and Check.wildPrecision prove the general digit bounds. Check.projectedCharacters combines both arguments.

## Keeping each exact image separately

For an affine map $u \mapsto Mu+c$ with integer data, [the engine](../../engine/affine_image.py) uses elementary integer row and column operations to find a diagonal matrix $LMR$. A nonzero diagonal entry must divide the corresponding coordinate of $L(v-c)$. Each remaining row must vanish. These conditions suffice. Divide the pivot coordinates, set free parameters to zero and multiply by $R$. For each map the generator emits both the conditions and explicit inverse witnesses. Lean checks the equivalence against the original matrix, without trusting the diagonalization.

[The application](images.py) generates six image proofs from supplied maps, including both Cassels–Guy maps and the three prime multipliers. At 71 the exact conditions on the first triple are $5\mid A_0$, $A_1=-1$, $A_2=0$. The second triple is

$$B=(5y-4z,-2y-2z,-y+z).$$

Its exact image is the plane $4B_0+B_1+18B_2=0$. The inverse is $y=B_0+4B_2$, $z=B_0+5B_2$. With both images imposed on **the same pair**, equality of the two norms is equivalent to the original integer problem. Check.simultaneousImages proves this in both directions.

### Why independent tests fail

For each of the nine residue pairs there are two different admissible witnesses.

* One has the exact first shape and lies off the second plane.
* The other is on the second plane and fails the exact first shape.

The supplied tables contain 18 witnesses from two searches on the relaxations. The first matched the signed norm of $(5x,-1,0)$ to that of $(9-2\beta^2)(a+b\beta+c\beta^2)$ with $b\ne2c$. The other matched the second image to triples in the first residue class outside its exact image. The size of either search plays no role in the proof. [Lean](OneSide.lean) checks every row, including its side, and the coverage of both tables. Replacing the first table with the second still covers every residue but fails verification.

Check.separateTests proves that **any two necessary predicates of these residues**, one obtained under each separate shape restriction, hold together at every projected input. Independent witnesses need not share a norm across the two tests. The statement leaves open arguments using a shared norm, other projections or the full pair of equations.
