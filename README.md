# Nagata compactification for pointed monoid schemes

This Lean 4 project accompanies Giovanni Rossanigo's article *Nagata compactification for pointed monoid schemes*. The main declaration is [`NagataVerification.PointedMonoidScheme.nagata_compactification`](NagataVerification/Theorem4_18.lean), corresponding to Theorem 4.18.

Given a separated morphism of finite type `f : X ⟶ S` of pointed monoid schemes and a quasi-compact, quasi-separated base `S`, the theorem constructs a factorization `j ≫ p = f`. Here `j` is a quasi-compact open immersion and `p` is proper in the congruence-space sense. On an affine neighborhood of every point of the compactification, the original open is a principal open defined by a cancellable element.

## Checking the code

Install [Elan](https://github.com/leanprover/elan) and run these commands in the directory containing `lean-toolchain` and `lakefile.toml`:

```sh
lake exe cache get
lake build
lake env lean NagataVerification/Audit.lean
python3 -m unittest discover -s scripts -p 'test_*.py'
```

Lean and mathlib are pinned. The axiom audit prints the dependencies of selected declarations and checks every imported project declaration for transitive dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. A forbidden dependency makes the audit fail.

## Does the formal statement match the manuscript?

Lean checks a proof of the proposition written in Lean. To connect that proof to the article, the hypotheses, conclusions, and definitions also have to be compared with the manuscript. A successful build alone does not make that comparison.

The declaration [`nagata_compactification_manuscript`](NagataVerification/ManuscriptStatement.lean) makes the main conclusion easier to inspect. Starting from a morphism with a closed diagonal, local finite type, and quasi-compactness tested on affine opens, over a quasi-compact and quasi-separated base, it produces:

- a factorization `j ≫ p = f`, with `j` a quasi-compact open immersion;
- a closed diagonal for `p`, local finite type, and quasi-compactness;
- a closed map on congruence spaces after **every** base change of `p`;
- an affine neighborhood of every point of the compactification on which the image of `j` is `D(t)` and multiplication by `t` is injective.

This is a proved consequence of `nagata_compactification`, not an additional assumption. It does not take a compactification, a gluing theorem, a valuation criterion, or a finite affine presentation as input. Neither the source nor the base is assumed to be normal, cancellative, torsion-free, or Noetherian.

The following comparison records the definitions inspected for Theorem 4.18 on 14 December 2026.

| Manuscript notion | Lean definition and comparison |
| --- | --- |
| Pointed monoid scheme and its morphisms | [`PointedMonoidScheme`](NagataVerification/PointedMonoidSchemes.lean) is a sheafed space locally isomorphic to an affine spectrum. Morphisms satisfy `PointedMonoidSheafedSpace.IsLocal`; `isLocal_iff_stalkMap_isUnit_iff` identifies this condition with reflection of units on every stalk. |
| Quasi-compact base and quasi-separated base | [`IsQuasiCompactScheme` and `IsQuasiSeparatedScheme`](NagataVerification/Definition2_27.lean) require compactness of the whole space and of intersections of affine open charts. Lean's `IsCompact` does not assume Hausdorffness. |
| Quasi-compact morphism | [`IsQuasiCompact`](NagataVerification/Definition3_7.lean) tests inverse images of all quasi-compact opens. [`isQuasiCompact_iff_affine_tests`](NagataVerification/Definition2_27.lean) proves equivalence with the affine tests used in the manuscript and in the explicit statement. |
| Finite type | [`OfFiniteType`](NagataVerification/Definition3_7.lean) is local finite type together with quasi-compactness. Its local condition uses affine charts with a finitely generated coordinate monoid over the base, expressed by [`MonoidFiniteType`](NagataVerification/Lemma4_8.lean). |
| Closed immersion and separated morphism | [`IsClosedImmersion`](NagataVerification/Definition2_20.lean) requires every affine pullback to be induced by a surjective coordinate homomorphism. [`IsSeparated`](NagataVerification/Definition3_7.lean) requires the diagonal to be such a closed immersion. Closedness of its image on congruence spaces is not substituted for this condition. |
| Congruence space | [`CongruencePoint`](NagataVerification/Construction3_2.lean) uses prime congruences on stalks with prescribed support. `affineHomeomorph` identifies this space on an affine scheme with its space of prime congruences; `toAffine_map` identifies the induced maps, and `range_map_openImmersion` describes open restriction. |
| Proper morphism | [`IsProper`](NagataVerification/Definition3_9.lean) is separatedness, finite type, and universal closedness on congruence spaces. `IsUniversallyClosed` quantifies over all base changes. |
| Open immersion | The conclusion uses `SheafedSpace.IsOpenImmersion`, which includes the structure sheaf, not just the underlying topological map. [`IsOpenImmersion.exists_iso_restrict`](NagataVerification/Definition2_20.lean) identifies its domain with the restriction to its image. |
| Condition on the boundary | [`HasCancellableBoundary`](NagataVerification/Lemma4_12.lean) requires an affine chart around every point, a principal open equal to the inverse image of the original open, and `∀ a b, t * a = t * b → a = b`. The explicit statement unfolds this condition. |

No discrepancy was found in this comparison of the main statement and these definitions. The existing [idempotent-double example](NagataVerification/Example3_16.lean) also checks an important distinction: unique valuative lifts do not imply the formal `IsSeparated` condition.

**Scope of this check.** This was a targeted, assistant-performed comparison, not a separate human review or a new review of every intermediate manuscript result. The explicit theorem still uses the definitions linked above; it cannot certify their informal interpretation by itself. The inventory therefore retains its review flags. A researcher can review the explicit statement and this definition table without first following the entire formal proof.

The manuscript snapshot compared here has SHA-256 `1197289f547192b5cec7b1c61ae7e28abf7ebddc56772fb94223587cb8b99ac1` (`nagata.tex`, label `thm:discrete-pointed-nagata`). This fingerprint identifies the reviewed local source; the manuscript is not bundled in this repository.

The local validation of this snapshot passed: `lake build` (2,804 jobs), the axiom audit (4,302 kernel declarations, including 2,986 theorems, in 128 project modules), and the eight inventory tests. The new explicit theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Following the main proof

1. [Proposition 4.3](NagataVerification/Proposition4_3Projective.lean) embeds an affine source in relative projective space. [Proposition 4.9](NagataVerification/Proposition4_9.lean) makes a strict transform an open immersion.
2. [Corollary 4.10](NagataVerification/Corollary4_10Extension.lean) constructs a proper extension with a closed graph. [Lemma 4.13](NagataVerification/Lemma4_13.lean) proves properness using valuation diagrams whose fraction-group map lands in the prescribed open.
3. [Lemma 4.14](NagataVerification/Lemma4_14Towers.lean) constructs common refinements of modifications. [Proposition 4.16](NagataVerification/Proposition4_16Gluing.lean) proves separatedness of the gluing by checking the diagonal on its open charts.
4. [Proposition 4.17](NagataVerification/Proposition4_17Complete.lean) combines compactifications of two opens. [Theorem 4.18](NagataVerification/Theorem4_18.lean) applies finite induction and refines the boundary.

[Theorem 3.15](NagataVerification/Theorem3_15.lean) gives the revised valuative criteria. [Example 3.16](NagataVerification/Example3_16.lean) gives the idempotent double: every valuation diagram admits a unique lift, while the morphism is not separated. The [realization calculation](NagataVerification/IdempotentDoubleRealization.lean) is used in Example 3.18.

## Correspondence with the revised manuscript

The table follows the current order, including unnumbered introductory statements and the warning in Section 3. The [statement ledger](verification-status.json) records labels, numbers, normalized statement and proof hashes, source modules, and previously associated declarations. Changes of indentation and line wrapping do not invalidate a match. Changes of wording or mathematics flag it for review.

The earlier claim that 55 of 56 entries were fully formalized described a previous manuscript and is not a coverage claim for this revision. A successful build and axiom audit check the Lean code; they do not establish that every revised statement has the same hypotheses and conclusion as its associated declaration. Rows marked **Review needed** retain or suggest a correspondence that still needs that separate check. **Not yet mapped** means that no correspondence is recorded, not that the statement is false.

The fan-completion material remains partial: the code treats rank one, while classification by fans and completion in arbitrary rank are external ingredients. Results removed from the numbered manuscript can remain useful supporting code; the proper graph lemma is in [ProperGraph.lean](NagataVerification/ProperGraph.lean), and the comparison of valuation tests is in [ValuativeRealization.lean](NagataVerification/ValuativeRealization.lean). Historical ledger entries are kept separately from the current table. The [module migration map](module-renames.json) records the old and new import paths; declaration names, including `nagata_compactification`, are unchanged.

<!-- manuscript-inventory:start -->

| Article | Subject | Correspondence | Lean source |
| --- | --- | --- | --- |
| Introduction (definition) | Compactification | Review needed | [Proposition4_3.lean](NagataVerification/Proposition4_3.lean) |
| Introduction (theorem) | Compactification theorem | Review needed | [Theorem4_18.lean](NagataVerification/Theorem4_18.lean) |
| 2.1 | Pointed commutative monoids | Review needed | [Definition2_1.lean](NagataVerification/Definition2_1.lean) |
| 2.2 | Polynomial pointed monoids | Review needed | [Remark2_2.lean](NagataVerification/Remark2_2.lean) |
| 2.3 | Finite type for monoids | Review needed | [Definition2_3.lean](NagataVerification/Definition2_3.lean) |
| 2.4 | Ideals and prime ideals | Review needed | [Definition2_4.lean](NagataVerification/Definition2_4.lean) |
| 2.5 | Finitely generated ideals | Review needed | [Definition2_4.lean](NagataVerification/Definition2_4.lean) |
| 2.6 | Union of ideals and the unique maximal ideal | Review needed | [Definition2_4.lean](NagataVerification/Definition2_4.lean) |
| 2.7 | Local homomorphisms | Review needed | [PointedMonoidSchemes.lean](NagataVerification/PointedMonoidSchemes.lean) |
| 2.8 | Congruences and quotients | Review needed | [Definition2_8.lean](NagataVerification/Definition2_8.lean) |
| 2.9 | Quotients by kernel congruences | Review needed | [Definition2_8.lean](NagataVerification/Definition2_8.lean) |
| 2.10 | Quotient by an ideal | Review needed | [Definition2_8.lean](NagataVerification/Definition2_8.lean) |
| 2.11 | Localization | Review needed | [Definition2_11.lean](NagataVerification/Definition2_11.lean) |
| 2.12 | Construction by fractions | Review needed | [Definition2_11.lean](NagataVerification/Definition2_11.lean) |
| 2.13 | Localization at one element | Review needed | [Definition2_11.lean](NagataVerification/Definition2_11.lean) |
| 2.14 | Cancellation and fraction groups | Review needed | [Definition2_14.lean](NagataVerification/Definition2_14.lean) |
| 2.15 | Cancellation under localization | Review needed | [Remark2_15.lean](NagataVerification/Remark2_15.lean) |
| 2.16 | Spectrum and structure sheaf | Review needed | [PointedMonoidSchemes.lean](NagataVerification/PointedMonoidSchemes.lean) |
| 2.17 | Pointed monoid schemes | Review needed | [PointedMonoidSchemes.lean](NagataVerification/PointedMonoidSchemes.lean) |
| 2.18 | Morphisms of pointed monoid schemes | Review needed | [PointedMonoidSchemes.lean](NagataVerification/PointedMonoidSchemes.lean) |
| 2.19 | Global sections and the spectrum functor | Review needed | [PointedMonoidSchemes.lean](NagataVerification/PointedMonoidSchemes.lean) |
| 2.20 | Open, closed and affine morphisms | Review needed | [Definition2_20Affine.lean](NagataVerification/Definition2_20Affine.lean) |
| 2.21 | Boundary of an open subscheme | Review needed | [Definition4_2.lean](NagataVerification/Definition4_2.lean) |
| 2.22 | Unique closed point of an affine scheme | Review needed | [PointedMonoidSchemes.lean](NagataVerification/PointedMonoidSchemes.lean) |
| 2.23 | Affine opens are principal | Review needed | [Lemma2_23.lean](NagataVerification/Lemma2_23.lean) |
| 2.24 | Pushouts, fiber products and gluing | Review needed | [MonoidPushouts.lean](NagataVerification/MonoidPushouts.lean) · [FiberProductsAndGluing.lean](NagataVerification/FiberProductsAndGluing.lean) |
| 2.25 | Properties of closed immersions | Review needed | [Proposition3_10.lean](NagataVerification/Proposition3_10.lean) |
| 2.26 | Realization over a field | Review needed | [Construction2_26.lean](NagataVerification/Construction2_26.lean) · [RealizationGluing.lean](NagataVerification/RealizationGluing.lean) |
| 2.27 | Quasi-compactness and quasi-separatedness | Review needed | [Definition2_27.lean](NagataVerification/Definition2_27.lean) |
| 2.28 | Quasi-compactness calculus | Review needed | [Definition2_27Geometry.lean](NagataVerification/Definition2_27Geometry.lean) · [Definition3_7.lean](NagataVerification/Definition3_7.lean) · [Proposition3_10.lean](NagataVerification/Proposition3_10.lean) |
| 2.29 | Schematic image | Review needed | [Definition2_29.lean](NagataVerification/Definition2_29.lean) |
| 2.30 | Construction of the schematic image | Review needed | [Construction2_30Gluing.lean](NagataVerification/Construction2_30Gluing.lean) |
| 2.31 | Schematic density | Review needed | [Definition2_31.lean](NagataVerification/Definition2_31.lean) |
| 2.32 | Cancellable boundary and schematic density | Review needed | [Remark2_32.lean](NagataVerification/Remark2_32.lean) |
| 2.33 | Strict transform | Review needed | [Definition2_33.lean](NagataVerification/Definition2_33.lean) |
| 2.34 | Compatibility of schematic images | Review needed | [Lemma2_34.lean](NagataVerification/Lemma2_34.lean) |
| 2.35 | Projective spectrum | Review needed | [Construction2_35MProj.lean](NagataVerification/Construction2_35MProj.lean) |
| 2.36 | Projective spaces | Review needed | [PolynomialMProj.lean](NagataVerification/PolynomialMProj.lean) · [GradedProjectiveQuotientOver.lean](NagataVerification/GradedProjectiveQuotientOver.lean) |
| 2.37 | Ideal sheaves and invertibility | Review needed | [Definition2_37Subobject.lean](NagataVerification/Definition2_37Subobject.lean) |
| 2.38 | Ordinary vanishing loci | Review needed | [Notation2_38.lean](NagataVerification/Notation2_38.lean) |
| 2.39 | Rees monoid and blowup | Review needed | [Construction2_39MProj.lean](NagataVerification/Construction2_39MProj.lean) |
| 3.1 | Affine congruence spaces | Review needed | [Definition3_1.lean](NagataVerification/Definition3_1.lean) |
| 3.2 | Congruence spaces and their functoriality | Review needed | [Construction3_2.lean](NagataVerification/Construction3_2.lean) |
| 3.3 | Null-ideal map | Review needed | [Construction3_2.lean](NagataVerification/Construction3_2.lean) |
| 3.4 | Properties of the null-ideal map | Review needed | [Construction3_2.lean](NagataVerification/Construction3_2.lean) |
| 3.5 | Closed immersions on congruence spaces | Review needed | [Definition3_1.lean](NagataVerification/Definition3_1.lean) · [Construction3_2.lean](NagataVerification/Construction3_2.lean) |
| 3.6 | A congruence-space embedding need not be a closed immersion | Not yet mapped | — |
| 3.7 | Finite type and separatedness | Review needed | [Definition3_7.lean](NagataVerification/Definition3_7.lean) |
| 3.8 | Properties of realization | Review needed | [Proposition3_8.lean](NagataVerification/Proposition3_8.lean) · [RealizationPullbacks.lean](NagataVerification/RealizationPullbacks.lean) |
| 3.9 | Properness | Review needed | [Definition3_9.lean](NagataVerification/Definition3_9.lean) |
| 3.10 | Properness calculus | Review needed | [Proposition3_10.lean](NagataVerification/Proposition3_10.lean) |
| 3.11 | Finite type on quasi-compact opens | Review needed | [Remark3_11.lean](NagataVerification/Remark3_11.lean) |
| 3.12 | Valuation monoids | Review needed | [Definition3_12.lean](NagataVerification/Definition3_12.lean) |
| 3.13 | Valuative diagrams and their lifts | Review needed | [Theorem3_15.lean](NagataVerification/Theorem3_15.lean) |
| 3.14 | Valuative tests are local on the target | Review needed | [Theorem3_15.lean](NagataVerification/Theorem3_15.lean) |
| 3.15 | Valuative criteria | Review needed | [Theorem3_15.lean](NagataVerification/Theorem3_15.lean) |
| 3.16 | The idempotent-double counterexample | Review needed | [Example3_16.lean](NagataVerification/Example3_16.lean) · [IdempotentDoubleFunctor.lean](NagataVerification/IdempotentDoubleFunctor.lean) |
| 3.17 | Properness of projective space | Review needed | [Proposition3_17.lean](NagataVerification/Proposition3_17.lean) · [ProjectiveCompactificationMProj.lean](NagataVerification/ProjectiveCompactificationMProj.lean) |
| 3.18 | Realization and failure of reflection | Review needed | [IdempotentDoubleRealization.lean](NagataVerification/IdempotentDoubleRealization.lean) · [IdempotentDoubleFunctor.lean](NagataVerification/IdempotentDoubleFunctor.lean) |
| 4.1 | Necessary conditions for compactification | Review needed | [Proposition4_1.lean](NagataVerification/Proposition4_1.lean) |
| 4.2 | Modifications preserving an open subscheme | Review needed | [Definition4_2.lean](NagataVerification/Definition4_2.lean) |
| 4.3 | Compactification of an affine source | Review needed | [ProjectiveCompactificationMProj.lean](NagataVerification/ProjectiveCompactificationMProj.lean) |
| 4.4 | Universal property and charts of blowups | Review needed | [Lemma4_4.lean](NagataVerification/Lemma4_4.lean) |
| 4.5 | Properness of modifications | Review needed | [Definition4_2.lean](NagataVerification/Definition4_2.lean) |
| 4.6 | Separation of boundary closures | Review needed | [Lemma4_6Geometry.lean](NagataVerification/Lemma4_6Geometry.lean) |
| 4.7 | Extension of ideals | Review needed | [Lemma4_7.lean](NagataVerification/Lemma4_7.lean) |
| 4.8 | Construction using fractions | Review needed | [Lemma4_8Geometry.lean](NagataVerification/Lemma4_8Geometry.lean) |
| 4.9 | An open immersion after modification | Review needed | [Proposition4_9.lean](NagataVerification/Proposition4_9.lean) |
| 4.10 | Proper extension with a closed graph | Review needed | [Corollary4_10Extension.lean](NagataVerification/Corollary4_10Extension.lean) |
| 4.11 | A dense open missing a valuative obstruction | Review needed | [Example4_11.lean](NagataVerification/Example4_11.lean) |
| 4.12 | Density of the complement of a cancellable boundary | Review needed | [Lemma4_12.lean](NagataVerification/Lemma4_12.lean) |
| 4.13 | Properness tested on the boundary complement | Review needed | [Lemma4_13.lean](NagataVerification/Lemma4_13.lean) |
| 4.14 | Strict transforms and common refinements | Review needed | [Lemma4_14Towers.lean](NagataVerification/Lemma4_14Towers.lean) |
| 4.15 | Isomorphism near a closure | Review needed | [Lemma4_15.lean](NagataVerification/Lemma4_15.lean) |
| 4.16 | Separated gluing | Review needed | [Proposition4_16Gluing.lean](NagataVerification/Proposition4_16Gluing.lean) |
| 4.17 | Binary compactification | Review needed | [Proposition4_17Complete.lean](NagataVerification/Proposition4_17Complete.lean) |
| 4.18 | Nagata compactification | Review needed | [Theorem4_18.lean](NagataVerification/Theorem4_18.lean) · [ManuscriptStatement.lean](NagataVerification/ManuscriptStatement.lean) |
| 4.19 | Toric compactification | Review needed | [Remark4_19Fan.lean](NagataVerification/Remark4_19Fan.lean) · [Remark4_19Geometry.lean](NagataVerification/Remark4_19Geometry.lean) · [Remark4_19Lattice.lean](NagataVerification/Remark4_19Lattice.lean) |

<!-- manuscript-inventory:end -->

To refresh the inventory and this table against a local manuscript:

```sh
python3 scripts/update_inventory.py /path/to/nagata.tex
python3 scripts/update_inventory.py /path/to/nagata.tex --check
```

The default manuscript path is `../nagata.tex`. The proof build, axiom audit, and inventory-script tests do not require that external file.
