# Nagata compactification for pointed monoid schemes

This Lean 4 project accompanies Giovanni Rossanigo's article *Nagata compactification for pointed monoid schemes*. Its main declaration is [`NagataVerification.PointedMonoidScheme.nagata_compactification`](NagataVerification/Theorem4_17.lean).

Given a separated finite-type morphism `f : X ⟶ S` of pointed monoid schemes and a quasi-compact, quasi-separated base `S`, the theorem constructs a factorization `j ≫ p = f`. The morphism `j` is a quasi-compact open immersion, `p` is proper in the congruence-space sense, and the open is locally principal with a cancellable defining element.

## Checking the code

Install [Elan](https://github.com/leanprover/elan) and run these commands in the directory containing `lean-toolchain` and `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean NagataVerification/Audit.lean
```

The project pins both Lean and mathlib. The last command prints the axiom dependencies of selected declarations, then checks every imported project declaration for transitive dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. A failure makes the audit exit with an error.

## Following the main proof

1. [Proposition 4.3](NagataVerification/Proposition4_3Projective.lean) embeds an affine source in a proper model. [Proposition 4.8](NagataVerification/Proposition4_8.lean) makes a strict transform an open immersion.
2. [Corollary 4.9](NagataVerification/Corollary4_9Extension.lean) constructs a proper extension with closed graph. [Lemma 4.12](NagataVerification/Lemma4_12.lean) gives an intrinsic valuative argument on the complement of a cancellable boundary.
3. [Lemma 4.13](NagataVerification/Lemma4_13Towers.lean) constructs the common refinement as a schematic image. [Proposition 4.15](NagataVerification/Proposition4_15Gluing.lean) proves separatedness by checking the diagonal on the glued charts.
4. [Proposition 4.16](NagataVerification/Proposition4_16Complete.lean) combines compactifications of two opens. [Theorem 4.17](NagataVerification/Theorem4_17.lean) applies finite induction and refines the boundary.

The [revised valuative criteria](NagataVerification/Theorem3_6.lean) and the [idempotent-double counterexample](NagataVerification/Theorem3_6Counterexample.lean) explain the closed-graph step. Every valuation square for the double has a unique lift, while its mixed diagonal has a nonaffine inverse image over an affine chart.

## Coverage of the manuscript

The inventory counts each of the 56 statement environments once, including the introductory statement of the main theorem, numbered definitions and remarks. **55 of 56 (98.2%)** are fully formalized. 1 have partial coverage and 0 are open. The [statement ledger](verification-status.json) records the precise scope and declaration names for each entry. The counts weight all entries equally. The relative graph construction in Remark 4.18 is checked. Classification by fans and completion of fans in arbitrary rank are the remaining external ingredients.

| Article | Subject | Status | Lean source |
| --- | --- | --- | --- |
| 1.1 | Compactification theorem | Verified | [Theorem4_17.lean](NagataVerification/Theorem4_17.lean) |
| 2.1 | Pointed commutative monoids | Verified | [Definition2_1.lean](NagataVerification/Definition2_1.lean) |
| 2.2 | Polynomial pointed monoids | Verified | [Definition2_2.lean](NagataVerification/Definition2_2.lean) |
| 2.3 | Finite type for monoids | Verified | [Definition2_3.lean](NagataVerification/Definition2_3.lean) |
| 2.4 | Ideals and prime ideals | Verified | [Definition2_4.lean](NagataVerification/Definition2_4.lean) |
| 2.5 | Congruences and quotients | Verified | [Definition2_5.lean](NagataVerification/Definition2_5.lean) |
| 2.6 | Localization | Verified | [Definition2_6.lean](NagataVerification/Definition2_6.lean) |
| 2.7 | Cancellation and fractions | Verified | [Definition2_7.lean](NagataVerification/Definition2_7.lean) |
| 2.8 | Cancellation in the fraction group | Verified | [Remark2_8.lean](NagataVerification/Remark2_8.lean) |
| 2.9 | Balanced pushouts | Verified | [Notation2_9.lean](NagataVerification/Notation2_9.lean) |
| 2.10 | Pointed monoid schemes | Verified | [Definition2_10.lean](NagataVerification/Definition2_10.lean) |
| 2.11 | Open, closed and affine morphisms | Verified | [Definition2_11Affine.lean](NagataVerification/Definition2_11Affine.lean) |
| 2.12 | Affine opens are principal | Verified | [Lemma2_12.lean](NagataVerification/Lemma2_12.lean) |
| 2.13 | Ideal sheaves and invertibility | Verified | [Definition2_13Subobject.lean](NagataVerification/Definition2_13Subobject.lean) |
| 2.14 | Ordinary vanishing loci | Verified | [Notation2_14.lean](NagataVerification/Notation2_14.lean) |
| 2.15 | Fiber products and gluing | Verified | [Remark2_15.lean](NagataVerification/Remark2_15.lean) |
| 2.16 | Realization over a ring | Verified | [RealizationGluing.lean](NagataVerification/RealizationGluing.lean) |
| 2.17 | Realization and geometric operations | Verified | [RealizationPullbacks.lean](NagataVerification/RealizationPullbacks.lean) |
| 2.18 | Quasi-compactness and quasi-separatedness | Verified | [Definition2_18.lean](NagataVerification/Definition2_18.lean) |
| 2.19 | Schematic image | Verified | [Definition2_19.lean](NagataVerification/Definition2_19.lean) |
| 2.20 | Construction of the schematic image | Verified | [Construction2_20Gluing.lean](NagataVerification/Construction2_20Gluing.lean) |
| 2.21 | Schematic density | Verified | [Definition2_21.lean](NagataVerification/Definition2_21.lean) |
| 2.22 | Cancellable boundary and density | Verified | [Remark2_22.lean](NagataVerification/Remark2_22.lean) |
| 2.23 | Strict transform | Verified | [Definition2_23.lean](NagataVerification/Definition2_23.lean) |
| 2.24 | Compatibility of schematic images | Verified | [Lemma2_24.lean](NagataVerification/Lemma2_24.lean) |
| 2.25 | Projective spectrum | Verified | [Definition2_25MProj.lean](NagataVerification/Definition2_25MProj.lean) |
| 2.26 | Blowups from the Rees monoid | Verified | [Definition2_26MProj.lean](NagataVerification/Definition2_26MProj.lean) |
| 3.1 | Affine congruence spaces | Verified | [Definition3_1.lean](NagataVerification/Definition3_1.lean) |
| 3.2 | The congruence space of a scheme | Verified | [Definition3_2.lean](NagataVerification/Definition3_2.lean) |
| 3.3 | Finite type and separatedness | Verified | [Definition3_3.lean](NagataVerification/Definition3_3.lean) |
| 3.4 | Properness | Verified | [Definition3_4.lean](NagataVerification/Definition3_4.lean) |
| 3.5 | Valuation monoids | Verified | [Definition3_5.lean](NagataVerification/Definition3_5.lean) |
| 3.6 | Valuative criteria | Verified | [Theorem3_6.lean](NagataVerification/Theorem3_6.lean) |
| 3.7 | Comparison with valuation rings | Verified | [Theorem3_7.lean](NagataVerification/Theorem3_7.lean) |
| 3.8 | Properness calculus | Verified | [Proposition3_8.lean](NagataVerification/Proposition3_8.lean) |
| 3.9 | Finite type on quasi-compact opens | Verified | [Remark3_9.lean](NagataVerification/Remark3_9.lean) |
| 3.10 | Properness of projective space | Verified | [Proposition3_10.lean](NagataVerification/Proposition3_10.lean) |
| 3.11 | Properness of the graph factorization | Verified | [Lemma3_11.lean](NagataVerification/Lemma3_11.lean) |
| 4.1 | Necessary conditions for compactification | Verified | [Proposition4_1.lean](NagataVerification/Proposition4_1.lean) |
| 4.2 | Modifications | Verified | [Definition4_2.lean](NagataVerification/Definition4_2.lean) |
| 4.3 | Compactification of an affine source | Verified | [ProjectiveCompactificationMProj.lean](NagataVerification/ProjectiveCompactificationMProj.lean) |
| 4.4 | Universal blowup | Verified | [Lemma4_4.lean](NagataVerification/Lemma4_4.lean) |
| 4.5 | Separation of the boundary | Verified | [Lemma4_5Geometry.lean](NagataVerification/Lemma4_5Geometry.lean) |
| 4.6 | Extension of ideals | Verified | [Lemma4_6.lean](NagataVerification/Lemma4_6.lean) |
| 4.7 | Fraction charts | Verified | [Lemma4_7Geometry.lean](NagataVerification/Lemma4_7Geometry.lean) |
| 4.8 | Open immersion after modification | Verified | [Proposition4_8.lean](NagataVerification/Proposition4_8.lean) |
| 4.9 | Proper extension with closed graph | Verified | [Corollary4_9Extension.lean](NagataVerification/Corollary4_9Extension.lean) |
| 4.10 | A dense open that misses a valuative obstruction | Verified | [Example4_10.lean](NagataVerification/Example4_10.lean) |
| 4.11 | Cancellable-boundary density | Verified | [Lemma4_11.lean](NagataVerification/Lemma4_11.lean) |
| 4.12 | Testing properness on the boundary complement | Verified | [Lemma4_12.lean](NagataVerification/Lemma4_12.lean) |
| 4.13 | Strict transforms under blowups | Verified | [Lemma4_13Towers.lean](NagataVerification/Lemma4_13Towers.lean) |
| 4.14 | Isomorphism near a closure | Verified | [Lemma4_14.lean](NagataVerification/Lemma4_14.lean) |
| 4.15 | Separated gluing | Verified | [Proposition4_15Gluing.lean](NagataVerification/Proposition4_15Gluing.lean) |
| 4.16 | Binary compactification | Verified | [Proposition4_16Complete.lean](NagataVerification/Proposition4_16Complete.lean) |
| 4.17 | Compactification with cancellable boundary | Verified | [Theorem4_17.lean](NagataVerification/Theorem4_17.lean) |
| 4.18 | Toric compactification | Partial | [Remark4_18.lean](NagataVerification/Remark4_18.lean) · [rank-one fan](NagataVerification/Remark4_18Fan.lean) · [projective line](NagataVerification/Remark4_18Geometry.lean) |

To refresh the ledger against a local manuscript, run `python3 scripts/update_inventory.py /path/to/nagata.tex`. The default source location is `../nagata.tex`. Changed statements are flagged for review. The proof build and axiom audit run independently of that file.
