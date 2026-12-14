# Reading the paper alongside the Lean proof

The paper and the code organize the argument differently. A definition in the paper may be implemented by a structure together with several equivalences, while a lemma with three conclusions may correspond to three separate Lean theorems. The purpose of this page is to make those connections explicit, so that a reader can move from an assertion in the paper to the code that proves it.

The comparison on 14 December 2026 covers all 78 entries in the current manuscript. It checks hypotheses, conclusions, and the definitions needed to interpret them. **Matched** means that the assertion is covered by the listed declarations, sometimes under weaker hypotheses. **Partial** means that the code covers only part of the entry; the missing assertion is stated below. **Notation** marks the single entry that introduces a name without adding a mathematical assertion.

There are 76 matched entries, one partial entry, and one notation entry. The remaining partial entry is 4.19, which requires classification by fans and completion in arbitrary rank.

Construction 2.35 now includes the comparison with localization in any degree-zero element of an arbitrary graded monoid. The proof first constructs the grading after localization, then identifies the degree-zero charts and checks that their maps agree on intersections. It follows that the localized projective spectrum is the inverse image of the corresponding principal open in the base. The code gives this isomorphism and verifies its restriction to each chart. The seven other entries recently completed are 2.19, 2.28, 2.33, 2.39, 3.14, 4.3, and 4.5; their notes below describe the constructions.

Theorem 4.18 is matched in full, including its condition on the boundary. Its proof uses the constructions established in the development and does not assume the missing assertions about fans.

This comparison was performed by Codex. It records an inspection of the statements and definitions, rather than a separate human review of the manuscript proofs. Lean checks the formal proofs; the connection with the paper is explained here so that it can also be inspected mathematically.

## Where each assertion is proved

<!-- manuscript-inventory:start -->

| Article | Subject | Correspondence | Lean source |
| --- | --- | --- | --- |
| Introduction (definition) | Compactification | Matched | [Proposition4_17.lean](../NagataVerification/Proposition4_17.lean) |
| Introduction (theorem) | Compactification theorem | Matched | [Theorem4_18.lean](../NagataVerification/Theorem4_18.lean) |
| 2.1 | Pointed commutative monoids | Matched | [Definition2_1.lean](../NagataVerification/Definition2_1.lean) |
| 2.2 | Polynomial pointed monoids | Matched | [Remark2_2.lean](../NagataVerification/Remark2_2.lean) |
| 2.3 | Finite type for monoids | Matched | [Definition2_3.lean](../NagataVerification/Definition2_3.lean) |
| 2.4 | Ideals and prime ideals | Matched | [Definition2_4.lean](../NagataVerification/Definition2_4.lean) |
| 2.5 | Finitely generated ideals | Matched | [Definition2_4.lean](../NagataVerification/Definition2_4.lean) |
| 2.6 | Union of ideals and the unique maximal ideal | Matched | [Definition2_4.lean](../NagataVerification/Definition2_4.lean) · [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) |
| 2.7 | Local homomorphisms | Matched | [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) |
| 2.8 | Congruences and quotients | Matched | [Definition2_8.lean](../NagataVerification/Definition2_8.lean) |
| 2.9 | Quotients by kernel congruences | Matched | [Definition2_8.lean](../NagataVerification/Definition2_8.lean) |
| 2.10 | Quotient by an ideal | Matched | [Definition2_8.lean](../NagataVerification/Definition2_8.lean) |
| 2.11 | Localization | Matched | [Definition2_11.lean](../NagataVerification/Definition2_11.lean) |
| 2.12 | Construction by fractions | Matched | [Definition2_11.lean](../NagataVerification/Definition2_11.lean) |
| 2.13 | Localization at one element | Matched | [Definition2_11.lean](../NagataVerification/Definition2_11.lean) |
| 2.14 | Cancellation and fraction groups | Matched | [Definition2_14.lean](../NagataVerification/Definition2_14.lean) |
| 2.15 | Cancellation under localization | Matched | [Remark2_15.lean](../NagataVerification/Remark2_15.lean) |
| 2.16 | Spectrum and structure sheaf | Matched | [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) |
| 2.17 | Pointed monoid schemes | Matched | [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) |
| 2.18 | Morphisms of pointed monoid schemes | Matched | [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) |
| 2.19 | Global sections and the spectrum functor | Matched | [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) · [Remark2_19Adjunction.lean](../NagataVerification/Remark2_19Adjunction.lean) |
| 2.20 | Open, closed and affine morphisms | Matched | [Definition2_20.lean](../NagataVerification/Definition2_20.lean) · [Definition2_20Affine.lean](../NagataVerification/Definition2_20Affine.lean) |
| 2.21 | Boundary of an open subscheme | Notation | — |
| 2.22 | Unique closed point of an affine scheme | Matched | [Lemma2_22.lean](../NagataVerification/Lemma2_22.lean) · [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) |
| 2.23 | Affine opens are principal | Matched | [Lemma2_23.lean](../NagataVerification/Lemma2_23.lean) |
| 2.24 | Pushouts, fiber products and gluing | Matched | [MonoidPushouts.lean](../NagataVerification/MonoidPushouts.lean) · [FiberProductsAndGluing.lean](../NagataVerification/FiberProductsAndGluing.lean) |
| 2.25 | Properties of closed immersions | Matched | [Proposition3_10.lean](../NagataVerification/Proposition3_10.lean) |
| 2.26 | Realization over a field | Matched | [Construction2_26.lean](../NagataVerification/Construction2_26.lean) · [RealizationGluing.lean](../NagataVerification/RealizationGluing.lean) |
| 2.27 | Quasi-compactness and quasi-separatedness | Matched | [Definition2_27.lean](../NagataVerification/Definition2_27.lean) · [Definition3_7.lean](../NagataVerification/Definition3_7.lean) |
| 2.28 | Quasi-compactness calculus | Matched | [Definition2_27.lean](../NagataVerification/Definition2_27.lean) · [Definition2_27Geometry.lean](../NagataVerification/Definition2_27Geometry.lean) · [Definition3_7.lean](../NagataVerification/Definition3_7.lean) · [Proposition3_10.lean](../NagataVerification/Proposition3_10.lean) · [Lemma2_28.lean](../NagataVerification/Lemma2_28.lean) |
| 2.29 | Schematic image | Matched | [Definition2_29.lean](../NagataVerification/Definition2_29.lean) |
| 2.30 | Construction of the schematic image | Matched | [Construction2_30Gluing.lean](../NagataVerification/Construction2_30Gluing.lean) |
| 2.31 | Schematic density | Matched | [Definition2_31.lean](../NagataVerification/Definition2_31.lean) |
| 2.32 | Cancellable boundary and schematic density | Matched | [Remark2_32.lean](../NagataVerification/Remark2_32.lean) |
| 2.33 | Strict transform | Matched | [Definition2_33.lean](../NagataVerification/Definition2_33.lean) · [Definition2_33General.lean](../NagataVerification/Definition2_33General.lean) |
| 2.34 | Compatibility of schematic images | Matched | [Lemma2_34.lean](../NagataVerification/Lemma2_34.lean) |
| 2.35 | Projective spectrum | Matched | [MonoidGrading.lean](../NagataVerification/MonoidGrading.lean) · [MonoidGradingOverlap.lean](../NagataVerification/MonoidGradingOverlap.lean) · [Construction2_35MProj.lean](../NagataVerification/Construction2_35MProj.lean) · [MonoidGradingLocalization.lean](../NagataVerification/MonoidGradingLocalization.lean) · [MProjLocalizationCharts.lean](../NagataVerification/MProjLocalizationCharts.lean) · [MProjLocalization.lean](../NagataVerification/MProjLocalization.lean) |
| 2.36 | Projective spaces | Matched | [PolynomialMProj.lean](../NagataVerification/PolynomialMProj.lean) · [Proposition3_17.lean](../NagataVerification/Proposition3_17.lean) · [Proposition3_17.lean](../NagataVerification/Proposition3_17.lean) · [GradedProjectiveQuotient.lean](../NagataVerification/GradedProjectiveQuotient.lean) |
| 2.37 | Ideal sheaves and invertibility | Matched | [Definition2_37.lean](../NagataVerification/Definition2_37.lean) · [Definition2_37Subobject.lean](../NagataVerification/Definition2_37Subobject.lean) |
| 2.38 | Ordinary vanishing loci | Matched | [Notation2_38.lean](../NagataVerification/Notation2_38.lean) |
| 2.39 | Rees monoid and blowup | Matched | [Construction2_39MProj.lean](../NagataVerification/Construction2_39MProj.lean) · [Construction2_39Localization.lean](../NagataVerification/Construction2_39Localization.lean) |
| 3.1 | Affine congruence spaces | Matched | [Definition3_1.lean](../NagataVerification/Definition3_1.lean) |
| 3.2 | Congruence spaces and their functoriality | Matched | [Definition3_1.lean](../NagataVerification/Definition3_1.lean) · [Construction3_2.lean](../NagataVerification/Construction3_2.lean) |
| 3.3 | Null-ideal map | Matched | [Definition3_1.lean](../NagataVerification/Definition3_1.lean) · [Construction3_2.lean](../NagataVerification/Construction3_2.lean) |
| 3.4 | Properties of the null-ideal map | Matched | [Construction3_2.lean](../NagataVerification/Construction3_2.lean) |
| 3.5 | Closed immersions on congruence spaces | Matched | [Definition3_1.lean](../NagataVerification/Definition3_1.lean) · [Construction3_2.lean](../NagataVerification/Construction3_2.lean) |
| 3.6 | A congruence-space embedding need not be a closed immersion | Matched | [Warning3_6.lean](../NagataVerification/Warning3_6.lean) |
| 3.7 | Finite type and separatedness | Matched | [Definition3_7.lean](../NagataVerification/Definition3_7.lean) |
| 3.8 | Properties of realization | Matched | [Proposition3_8.lean](../NagataVerification/Proposition3_8.lean) · [RealizationPullbacks.lean](../NagataVerification/RealizationPullbacks.lean) |
| 3.9 | Properness | Matched | [Definition3_9.lean](../NagataVerification/Definition3_9.lean) |
| 3.10 | Properness calculus | Matched | [Proposition3_10.lean](../NagataVerification/Proposition3_10.lean) |
| 3.11 | Finite type on quasi-compact opens | Matched | [Remark3_11.lean](../NagataVerification/Remark3_11.lean) |
| 3.12 | Valuation monoids | Matched | [Definition3_12.lean](../NagataVerification/Definition3_12.lean) |
| 3.13 | Valuative diagrams and their lifts | Matched | [Theorem3_15.lean](../NagataVerification/Theorem3_15.lean) |
| 3.14 | Valuative tests are local on the target | Matched | [PointedMonoidSchemes.lean](../NagataVerification/PointedMonoidSchemes.lean) · [Theorem3_15.lean](../NagataVerification/Theorem3_15.lean) · [Remark3_14.lean](../NagataVerification/Remark3_14.lean) |
| 3.15 | Valuative criteria | Matched | [Theorem3_15.lean](../NagataVerification/Theorem3_15.lean) |
| 3.16 | The idempotent-double counterexample | Matched | [Example3_16.lean](../NagataVerification/Example3_16.lean) |
| 3.17 | Properness of projective space | Matched | [Proposition3_17.lean](../NagataVerification/Proposition3_17.lean) · [ProjectiveCompactificationMProj.lean](../NagataVerification/ProjectiveCompactificationMProj.lean) |
| 3.18 | Realization and failure of reflection | Matched | [IdempotentDoubleRealization.lean](../NagataVerification/IdempotentDoubleRealization.lean) · [IdempotentDoubleFunctor.lean](../NagataVerification/IdempotentDoubleFunctor.lean) |
| 4.1 | Necessary conditions for compactification | Matched | [Proposition4_1.lean](../NagataVerification/Proposition4_1.lean) |
| 4.2 | Modifications preserving an open subscheme | Matched | [Definition4_2.lean](../NagataVerification/Definition4_2.lean) |
| 4.3 | Compactification of an affine source | Matched | [Proposition4_3Projective.lean](../NagataVerification/Proposition4_3Projective.lean) · [ProjectiveCompactificationMProj.lean](../NagataVerification/ProjectiveCompactificationMProj.lean) · [Proposition4_3Square.lean](../NagataVerification/Proposition4_3Square.lean) |
| 4.4 | Universal property and charts of blowups | Matched | [Lemma4_4.lean](../NagataVerification/Lemma4_4.lean) |
| 4.5 | Properness of modifications | Matched | [Definition4_2.lean](../NagataVerification/Definition4_2.lean) · [Remark4_5.lean](../NagataVerification/Remark4_5.lean) |
| 4.6 | Separation of boundary closures | Matched | [Lemma4_6Geometry.lean](../NagataVerification/Lemma4_6Geometry.lean) |
| 4.7 | Extension of ideals | Matched | [Lemma4_7.lean](../NagataVerification/Lemma4_7.lean) |
| 4.8 | Construction using fractions | Matched | [Lemma4_8Geometry.lean](../NagataVerification/Lemma4_8Geometry.lean) |
| 4.9 | An open immersion after modification | Matched | [Proposition4_9.lean](../NagataVerification/Proposition4_9.lean) |
| 4.10 | Proper extension with a closed graph | Matched | [Corollary4_10Extension.lean](../NagataVerification/Corollary4_10Extension.lean) |
| 4.11 | A dense open missing a valuative obstruction | Matched | [Example4_11.lean](../NagataVerification/Example4_11.lean) |
| 4.12 | Density of the complement of a cancellable boundary | Matched | [Lemma4_12.lean](../NagataVerification/Lemma4_12.lean) |
| 4.13 | Properness tested on the boundary complement | Matched | [Lemma4_13.lean](../NagataVerification/Lemma4_13.lean) |
| 4.14 | Strict transforms and common refinements | Matched | [Lemma4_14Towers.lean](../NagataVerification/Lemma4_14Towers.lean) |
| 4.15 | Isomorphism near a closure | Matched | [Lemma4_15.lean](../NagataVerification/Lemma4_15.lean) |
| 4.16 | Separated gluing | Matched | [Proposition4_16Gluing.lean](../NagataVerification/Proposition4_16Gluing.lean) |
| 4.17 | Binary compactification | Matched | [Proposition4_17Complete.lean](../NagataVerification/Proposition4_17Complete.lean) |
| 4.18 | Nagata compactification | Matched | [Theorem4_18.lean](../NagataVerification/Theorem4_18.lean) · [ManuscriptStatement.lean](../NagataVerification/ManuscriptStatement.lean) |
| 4.19 | Toric compactification | Partial | [Remark4_19.lean](../NagataVerification/Remark4_19.lean) · [Remark4_19Geometry.lean](../NagataVerification/Remark4_19Geometry.lean) · [Remark4_19Lattice.lean](../NagataVerification/Remark4_19Lattice.lean) |

<!-- manuscript-inventory:end -->

## Details of the comparison

<!-- comparison-details:start -->

### Introduction (definition) — Compactification

The definition includes the quasi-compact open immersion, proper structure map, and factorization over the base.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.HasCompactification`

</details>

### Introduction (theorem) — Compactification theorem

The introductory existence statement is a consequence of nagata_compactification under exactly the stated hypotheses.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.nagata_compactification`

</details>

### 2.1 — Pointed commutative monoids

The category allows the zero monoid; its maps preserve both zero and one. The initial and terminal objects are proved.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedCommMonCat`
- `NagataVerification.PointedCommMonCat.fieldOneIsInitial`
- `NagataVerification.PointedCommMonCat.zeroMonoidIsTerminal`

</details>

### 2.2 — Polynomial pointed monoids

PolynomialPointedMonoid represents the free algebra, and underHomEquiv gives the natural evaluation bijection. The index type can be specialized to Fin n.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.FreePointedMonoid`
- `NagataVerification.PolynomialPointedMonoid`
- `NagataVerification.PolynomialPointedMonoid.underHomEquiv`
- `NagataVerification.PolynomialPointedMonoid.underHomEquiv_natural`
- `NagataVerification.PolynomialPointedMonoid.range_eval`

</details>

### 2.3 — Finite type for monoids

Finite generation is equivalent to a surjective homomorphism from a polynomial pointed monoid, over the given base map.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.MonoidFiniteType`
- `NagataVerification.monoidFiniteType_iff_polynomial_quotient`

</details>

### 2.4 — Ideals and prime ideals

PointedIdeal adds zero membership to SemigroupIdeal; the latter alone would also allow the empty ideal. prime_iff proves the complement criterion.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedIdeal`
- `NagataVerification.PointedIdeal.prime_iff`

</details>

### 2.5 — Finitely generated ideals

The generated ideal uses insert 0 S, so the empty family generates precisely the zero ideal.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedIdeal.mem_generated_iff`

</details>

### 2.6 — Union of ideals and the unique maximal ideal

Union is defined for pointed ideals, and every proper ideal lies in the ideal of nonunits. Nontriviality matches the nonzero hypothesis.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedIdeal.union`
- `NagataVerification.PointedIdeal.le_nonunits_of_proper`
- `NagataVerification.PointedMonoidSpectrum.maximalPoint`

</details>

### 2.7 — Local homomorphisms

The local homomorphism condition is reflection of units. Preservation of units holds for every monoid homomorphism, so this is the stated equality of inverse images.

<details>
<summary>Lean declarations</summary>

- `IsLocalHom`

</details>

### 2.8 — Congruences and quotients

Con supplies the multiplicative equivalence relation. The pointed quotient map and its universal property, including the null ideal, are constructed.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.congruenceQuotientMap`
- `NagataVerification.congruenceQuotient_universal`
- `NagataVerification.congruenceNullIdeal`

</details>

### 2.9 — Quotients by kernel congruences

The quotient equivalence commutes with the surjection and preserves zero; its multiplicative inverse gives the pointed coordinate isomorphism.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.surjectiveQuotientEquiv`
- `NagataVerification.surjectiveQuotientEquiv_commutes`
- `NagataVerification.surjectiveQuotientEquiv_zero`

</details>

### 2.10 — Quotient by an ideal

The ideal congruence has exactly the stated relation. The zero fiber and universal property identify it with the congruence generated by the pairs (i,0).

<details>
<summary>Lean declarations</summary>

- `NagataVerification.idealCongruence`
- `NagataVerification.idealQuotient_eq_iff`
- `NagataVerification.idealQuotient_eq_zero_iff`
- `NagataVerification.idealQuotient_universal`

</details>

### 2.11 — Localization

The unique extension is proved for any submonoid of denominators, including one containing zero.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedLocalization.existsUnique_lift`

</details>

### 2.12 — Construction by fractions

The implementation uses mathlib localization, with the same multiplication and equality of fractions. fraction_eq_iff retains the extra multiplier needed without cancellation.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedLocalization.fraction_eq_iff`
- `NagataVerification.PointedLocalization.existsUnique_lift`

</details>

### 2.13 — Localization at one element

Localization.Away is localization at the powers of the chosen element.

<details>
<summary>Lean declarations</summary>

- `Localization.Away`

</details>

### 2.14 — Cancellation and fraction groups

Nontriviality and cancellation are separate typeclass assumptions in Lean. The pointed fraction group is the Grothendieck group of the nonzero elements with zero adjoined.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.cancellation_iff_isCancelMulZero`
- `NagataVerification.PointedFractionGroup`
- `NagataVerification.pointedFractionGroupMap`
- `NagataVerification.pointedFractionGroup_is_pointed_group`

</details>

### 2.15 — Cancellation under localization

Both injectivity assertions have the stated hypotheses. Cancellation of t includes multiplication against zero.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.cancellable_iff_localizationAway_injective`
- `NagataVerification.pointedFractionGroupMap_injective`

</details>

### 2.16 — Spectrum and structure sheaf

Prime ideals, principal opens, localization homeomorphisms, the sheaf of local fractions, and its values on principal opens give the construction in the paper.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidSpectrum.principalOpen_basis`
- `NagataVerification.PointedMonoidSpectrum.isClosed_vanishing`
- `NagataVerification.PointedMonoidSpectrum.localizationSpectrumHomeomorph`
- `NagataVerification.PointedMonoidSpectrum.pointedStructureSheaf`
- `NagataVerification.PointedMonoidSpectrum.principalSectionsEquiv`
- `NagataVerification.PointedMonoidSpectrum.principalSectionsEquiv_restriction`

</details>

### 2.17 — Pointed monoid schemes

PointedMonoidScheme is a locally affine sheafed space; IsAffine requires an isomorphism with an affine spectrum.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme`
- `NagataVerification.PointedMonoidScheme.IsAffine`
- `NagataVerification.PointedMonoidScheme.affine`

</details>

### 2.18 — Morphisms of pointed monoid schemes

The category uses the pushforward description of the sheaf map. isLocal_iff_stalkMap_isUnit_iff identifies its locality condition with the one in the paper.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidSheafedSpace.IsLocal`
- `NagataVerification.PointedMonoidSheafedSpace.isLocal_iff_stalkMap_isUnit_iff`

</details>

### 2.19 — Global sections and the spectrum functor

Affine global sections, full faithfulness, the essential image, and the empty spectrum are covered. The new adjunction constructs the global-sections functor on arbitrary pointed monoid schemes and proves its natural Hom correspondence with Spec by gluing affine maps.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidSpectrum.globalSectionsEquiv`
- `NagataVerification.PointedMonoidScheme.spectrumFunctorFullyFaithful`
- `NagataVerification.PointedMonoidScheme.spectrumFunctor_essImage_iff`
- `NagataVerification.PointedMonoidSpectrum.spectrum_isEmpty_of_subsingleton`
- `NagataVerification.PointedMonoidScheme.globalSections`
- `NagataVerification.PointedMonoidScheme.spectrumHomEquiv`
- `NagataVerification.PointedMonoidScheme.globalSectionsSpectrumAdjunction`

</details>

### 2.20 — Open, closed and affine morphisms

Open immersions are identified with restrictions of the structure sheaf. Closed immersions are affine and correspond to surjective coordinate homomorphisms.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.isOpenImmersion_iff_exists_iso_restrict`
- `NagataVerification.PointedMonoidScheme.IsAffineMorphism`
- `NagataVerification.PointedMonoidScheme.IsClosedImmersion`
- `NagataVerification.PointedMonoidScheme.IsClosedImmersion.isAffineMorphism`
- `NagataVerification.PointedMonoidScheme.affineMap_isClosedImmersion_iff`

</details>

### 2.21 — Boundary of an open subscheme

This introduces a name for the set-theoretic complement of an open. It adds no theorem or separate geometric structure.

### 2.22 — Unique closed point of an affine scheme

The new module proves specialization to the maximal point and characterizes closed singletons. The open-neighborhood assertion is the existing open_eq_univ_of_mem_maximalPoint.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidSpectrum.specializes_maximalPoint`
- `NagataVerification.PointedMonoidSpectrum.isClosed_singleton_iff`
- `NagataVerification.PointedMonoidSpectrum.open_eq_univ_of_mem_maximalPoint`

</details>

### 2.23 — Affine opens are principal

The nonempty affine-open hypothesis appears explicitly, and the conclusion includes an isomorphism over the original affine spectrum.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidSpectrum.open_range_eq_basicOpen`
- `NagataVerification.PointedMonoidScheme.affine_open_range_eq_basicOpen`
- `NagataVerification.PointedMonoidScheme.affine_open_is_principal`

</details>

### 2.24 — Pushouts, fiber products and gluing

The pushout gives the affine fiber product for arbitrary scheme test objects. General fiber products and the universal property of open gluing are also proved.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.existsUnique_openCover_desc`
- `NagataVerification.PointedMonoidScheme.isPullback_of_affine_tests`
- `NagataVerification.PointedMonoidScheme.affine_pushout_isPullback`
- `NagataVerification.PointedMonoidScheme.hasPullback_of_open_cover`
- `NagataVerification.PointedMonoidScheme.hasPullback_of_schemes`
- `NagataVerification.PointedMonoidScheme.glue_existsUnique_desc`

</details>

### 2.25 — Properties of closed immersions

The three assertions are covered by target-locality, composition, and arbitrary base change.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsClosedImmersion.of_targetOpenCover`
- `NagataVerification.PointedMonoidScheme.IsClosedImmersion.comp`
- `NagataVerification.PointedMonoidScheme.IsClosedImmersion.baseChange`

</details>

### 2.26 — Realization over a field

The monoid algebra has the stated basis and localization isomorphism. The global construction is a functor over Spec(k); Lean allows any commutative coefficient ring.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidAlgebra.basis`
- `NagataVerification.PointedMonoidAlgebra.adjunction`
- `NagataVerification.PointedMonoidAlgebra.awayEquiv`
- `NagataVerification.Realization.overFunctor`
- `NagataVerification.Realization.affineComparisonAll`
- `NagataVerification.Realization.localPointEquiv`

</details>

### 2.27 — Quasi-compactness and quasi-separatedness

The definitions agree, with isQuasiCompact_iff_affine_tests translating the implementation to the affine test in the paper.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsQuasiCompactScheme`
- `NagataVerification.PointedMonoidScheme.IsQuasiSeparatedScheme`
- `NagataVerification.PointedMonoidScheme.IsQuasiCompact`
- `NagataVerification.PointedMonoidScheme.isQuasiCompact_iff_affine_tests`

</details>

### 2.28 — Quasi-compactness calculus

All five parts are covered. The new results prove quasi-compactness for an arbitrary quasi-compact source and quasi-separated target, and identify absolute quasi-separatedness with quasi-compactness of the diagonal.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.isQuasiCompact_iff_affine_tests`
- `NagataVerification.PointedMonoidScheme.IsQuasiCompact.of_targetOpenCover`
- `NagataVerification.PointedMonoidScheme.IsQuasiCompact.comp`
- `NagataVerification.PointedMonoidScheme.IsQuasiCompact.baseChange`
- `NagataVerification.PointedMonoidScheme.IsQuasiCompact.source`
- `NagataVerification.PointedMonoidScheme.IsQuasiSeparatedScheme.isCompact_inter`
- `NagataVerification.PointedMonoidScheme.IsQuasiSeparatedScheme.isQuasiCompact_open`
- `NagataVerification.PointedMonoidScheme.IsQuasiSeparated.source`
- `NagataVerification.PointedMonoidScheme.IsQuasiSeparatedScheme.isQuasiCompact_fromAffine`
- `NagataVerification.PointedMonoidScheme.IsQuasiSeparatedScheme.isQuasiCompact_fromCompact`
- `NagataVerification.PointedMonoidScheme.quasiSeparatedScheme_iff_diagonal`

</details>

### 2.29 — Schematic image

IsSchematicImage states the initial closed-factorization property. Existence is separate, as in the paper; the predicate itself needs no quasi-compactness assumptions.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsSchematicImage`
- `NagataVerification.PointedMonoidScheme.IsSchematicImage.existsUnique_iso`
- `NagataVerification.PointedMonoidScheme.IsSchematicImage.comp_closed`

</details>

### 2.30 — Construction of the schematic image

The affine image is the kernel-congruence quotient; finite localization calculations, global existence, and compatibility with open restriction are proved. The existence theorem only needs quasi-compactness of the morphism.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.kernelQuotient_universal`
- `NagataVerification.kernelQuotient_localization`
- `NagataVerification.localizationFiniteProductEquiv`
- `NagataVerification.localizationFiniteEqualizerEquiv`
- `NagataVerification.PointedMonoidScheme.globalCoefficientMap`
- `NagataVerification.PointedMonoidScheme.factors_affine_quotient_iff`
- `NagataVerification.PointedMonoidScheme.exists_schematicImage_affine`
- `NagataVerification.PointedMonoidScheme.exists_power_of_equal_on_principal`
- `NagataVerification.PointedMonoidScheme.injectiveOnSections_of_injective_globalCoefficients`
- `NagataVerification.PointedMonoidScheme.exists_schematicImage_affine_with_injective_sections`
- `NagataVerification.PointedMonoidScheme.exists_schematicImage`
- `NagataVerification.PointedMonoidScheme.schematicImage_open_restriction`

</details>

### 2.31 — Schematic density

IsSchematicallyDense requires an open immersion and injectivity on sections over every open, which is injectivity of the sheaf comparison.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.InjectiveOnSections`
- `NagataVerification.PointedMonoidScheme.IsSchematicallyDense`
- `NagataVerification.PointedMonoidScheme.InjectiveOnSections.restrict_open`

</details>

### 2.32 — Cancellable boundary and schematic density

HasCancellableBoundary.isSchematicallyDense proves the implication with the local principal-open hypothesis in the statement.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.HasCancellableBoundary.on_affine_open`
- `NagataVerification.PointedMonoidScheme.HasCancellableBoundary.isSchematicallyDense`

</details>

### 2.33 — Strict transform

IsStrictTransformOver uses the full inverse image of the chosen open under an arbitrary original morphism. Only the base modification must preserve that open. Existence under quasi-compactness and uniqueness follow from the schematic image; the earlier common-open predicate is proved to be a special case.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsStrictTransform`
- `NagataVerification.PointedMonoidScheme.IsStrictTransform.existsUnique_iso`
- `NagataVerification.PointedMonoidScheme.IsStrictTransformOver`
- `NagataVerification.PointedMonoidScheme.exists_strictTransformOver`
- `NagataVerification.PointedMonoidScheme.IsStrictTransformOver.existsUnique_iso`
- `NagataVerification.PointedMonoidScheme.IsStrictTransform.to_general`

</details>

### 2.34 — Compatibility of schematic images

The iteration theorem has the common-open hypotheses of (1). precomp_dense proves (2), and only requires sectionwise injectivity for the restricted map.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.InjectiveOnSections.factor_closed`
- `NagataVerification.PointedMonoidScheme.IsSchematicImage.precomp_dense`
- `NagataVerification.PointedMonoidScheme.IsStrictTransform.of_schematicImage_iterated`
- `NagataVerification.PointedMonoidScheme.IsStrictTransform.iterate`

</details>

### 2.35 — Projective spectrum

The grading, degree-zero charts, overlaps, gluing, and structure morphism of general MProj are constructed. For an arbitrary element s of degree zero, the localization is graded by homogeneous numerators. The chart comparison sends (a/f^n)/s^m to (a/s^m)/f^n and commutes with the maps on overlaps. These chart isomorphisms give an isomorphism from MProj(R[1/s]) to the inverse image of D(s) under the structure morphism of MProj(R), with the canonical maps on every original chart. No cancellativity hypothesis is needed, and zero localizations are included.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.MonoidGrading`
- `NagataVerification.MonoidGrading.degreeZeroChart`
- `NagataVerification.MonoidGrading.chartRestrict_isLocalization`
- `NagataVerification.MonoidGrading.mProj`
- `NagataVerification.MonoidGrading.mProjToBase`
- `NagataVerification.MonoidGrading.standardChart_overlap`
- `NagataVerification.MonoidGrading.localizationGrading`
- `NagataVerification.MonoidGrading.localizationGrading_homogeneous_iff`
- `NagataVerification.MonoidGrading.localizationChartEquiv`
- `NagataVerification.MonoidGrading.localizationChartEquiv_fraction`
- `NagataVerification.MonoidGrading.localizationChartMap_restrict`
- `NagataVerification.MonoidGrading.localizedPositive_covers`
- `NagataVerification.MonoidGrading.mProjLocalizationIso`
- `NagataVerification.MonoidGrading.mProjLocalizationIso_chart`

</details>

### 2.36 — Projective spaces

Polynomial MProj is identified with the projective space assembled from the stated charts. Transition maps, base change, and closed immersions from graded surjections are proved.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.HomogeneousPolynomial.exists_projectiveIso_over`
- `NagataVerification.ProjectiveSpace.affineChart_transition`
- `NagataVerification.ProjectiveSpace.baseChange`
- `NagataVerification.MonoidGrading.mProj_closedImmersion_of_surjective`

</details>

### 2.37 — Ideal sheaves and invertibility

The concrete ideal sheaves are identified with subobjects of the sheaf with its pointed action. The finite affine presentations and invertibility criteria agree with the local conditions in the paper.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IdealSheaf`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.IsQuasiCoherent`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.HasFiniteAffinePresentations`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.IsInvertible`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.hasFiniteAffinePresentations_iff_onAffineOpens`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.isInvertible_iff_onAffineOpens`
- `NagataVerification.PointedMonoidScheme.PointedAction.idealSheafOrderIsoSubobject`
- `NagataVerification.PointedMonoidScheme.PointedAction.isFreeOfRankOne_iff_actionIso`

</details>

### 2.38 — Ordinary vanishing loci

The unit locus is defined by local membership of the unit section. Its complement is closed, and the affine formula is proved.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IdealSheaf.unitLocus`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.vanishingLocus`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.isClosed_vanishingLocus`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.mem_vanishingLocus_affineGenerated`

</details>

### 2.39 — Rees monoid and blowup

The Rees monoid has the stated graded pieces, identifies their zeros, and its MProj is identified over the base with the glued blowup. The new localization isomorphism sends (az^n)/t^m to (a/t^m)z^n and preserves every homogeneous piece. The geometric comparison with restriction to affine opens was already proved.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.reesCoefficients_eq_idealPower`
- `NagataVerification.ReesMonoid.ofTerm_eq_iff`
- `NagataVerification.ReesMonoid.grading`
- `NagataVerification.ReesMonoid.degreeZeroChart_eq`
- `NagataVerification.ReesMonoid.degreeZeroEquiv`
- `NagataVerification.ReesMonoid.chartInclusion_cover`
- `NagataVerification.blowupChart_isPullback_overlap`
- `NagataVerification.exists_proper_blowup`
- `NagataVerification.ReesMonoid.mProjBlowupIso`
- `NagataVerification.ReesMonoid.mProjBlowupIso_chart`
- `NagataVerification.ReesMonoid.mProjBlowupIso_over`
- `NagataVerification.ReesMonoid.constantZeroPart_bijective`
- `NagataVerification.AffineBlowupCover.isPullback_mProj`
- `NagataVerification.AffineBlowupCover.mProj_covers`
- `NagataVerification.ReesMonoid.relativeMProjBlowupIso`
- `NagataVerification.ReesMonoid.baseEquiv_symm_apply`
- `NagataVerification.ReesMonoid.map_homogeneous`
- `NagataVerification.ReesMonoid.localizationEquiv`
- `NagataVerification.ReesMonoid.localizationEquiv_fraction`
- `NagataVerification.ReesMonoid.localizationEquiv_fraction_homogeneous`

</details>

### 3.1 — Affine congruence spaces

PrimeCongruence is equivalent to a congruence with nonzero cancellative quotient, and its topology is generated by the stated inequalities.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PrimeCongruence`
- `NagataVerification.PrimeCongruence.quotient_cancellative`
- `NagataVerification.PrimeCongruence.ofCancellativeQuotient`
- `NagataVerification.PrimeCongruence.inequality`

</details>

### 3.2 — Congruence spaces and their functoriality

Pullback, its continuity, the localization correspondence, and the global functor are constructed. affineHomeomorph and the open-immersion range formula identify the stalk model with the gluing description.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PrimeCongruence.comap`
- `NagataVerification.PrimeCongruence.continuous_comap`
- `NagataVerification.PrimeCongruence.range_comap_away`
- `NagataVerification.PrimeCongruence.isOpenEmbedding_comap_away`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.affineHomeomorph`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.toAffine_map`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.functor`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.cover`

</details>

### 3.3 — Null-ideal map

The support point of CongruencePoint gives the null-ideal map, and nullIdeal_toAffine verifies the stated formula on each affine chart.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PrimeCongruence.nullIdeal`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.point`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.nullIdeal_toAffine`

</details>

### 3.4 — Properties of the null-ideal map

Continuity, surjectivity, and compatibility with open restriction are proved with no additional hypotheses.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.CongruencePoint.continuous_point`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.point_surjective`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.range_map_openImmersion`

</details>

### 3.5 — Closed immersions on congruence spaces

The specialization order, image of a quotient, and closed-embedding property are proved. Applying the surjective-map correspondence to the quotient map gives precisely the primes containing the congruence.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PrimeCongruence.specializes_iff`
- `NagataVerification.PrimeCongruence.range_comap_of_surjective`
- `NagataVerification.PrimeCongruence.isClosedEmbedding_comap_of_surjective`
- `NagataVerification.PointedMonoidScheme.CongruencePoint.isClosedEmbedding_map`

</details>

### 3.6 — A congruence-space embedding need not be a closed immersion

Warning3_6 constructs the three-element square-zero monoid, proves uniqueness of its prime congruence, and identifies the actual map on scheme congruence spaces with a homeomorphism. Its coordinate map is not surjective.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.SquareZeroExample.epsilon_squared`
- `NagataVerification.SquareZeroExample.epsilon_rel_zero`
- `NagataVerification.SquareZeroExample.congruenceHomeomorph`
- `NagataVerification.SquareZeroExample.schemeCongruenceHomeomorph_apply`
- `NagataVerification.SquareZeroExample.closed_embedding_not_closed_immersion`

</details>

### 3.7 — Finite type and separatedness

Local finite type uses affine coordinate maps; finite type adds quasi-compactness. The diagonal definitions and separated-implies-quasi-separated assertion agree.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.LocallyOfFiniteType`
- `NagataVerification.PointedMonoidScheme.OfFiniteType`
- `NagataVerification.PointedMonoidScheme.IsQuasiSeparated`
- `NagataVerification.PointedMonoidScheme.IsSeparated`
- `NagataVerification.PointedMonoidScheme.HasClosedDiagonal.isSeparated`
- `NagataVerification.PointedMonoidScheme.IsClosedImmersion.isQuasiCompact`
- `NagataVerification.PointedMonoidScheme.IsSeparated.isQuasiSeparated`

</details>

### 3.8 — Properties of realization

All five preservation assertions are proved for the realization functor, in fact over any commutative ring.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidAlgebra.map_isPushout`
- `NagataVerification.PointedMonoidAlgebra.map_finiteType`
- `NagataVerification.PointedMonoidAlgebra.map_surjective`
- `NagataVerification.PointedMonoidAlgebra.awayEquiv`
- `NagataVerification.Realization.realizeMap_isOpenImmersion`
- `NagataVerification.Realization.realizeMap_isClosedImmersion`
- `NagataVerification.Realization.realizeMap_isPullback`
- `NagataVerification.Realization.realizeMap_ofFiniteType`
- `NagataVerification.Realization.realizeMap_isSeparated`
- `NagataVerification.PointedMonoidAlgebra.pushoutTensorEquiv`

</details>

### 3.9 — Properness

Universal closedness is tested on congruence spaces after arbitrary base change. Properness also requires a closed diagonal and finite type.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsUniversallyClosed`
- `NagataVerification.PointedMonoidScheme.IsProper`
- `NagataVerification.PointedMonoidScheme.IsProper.isClosedMap`

</details>

### 3.10 — Properness calculus

Composition, base change, and locality on the target are proved for each property. Closed immersions are proper without extra base hypotheses.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.LocallyOfFiniteType.affine_pair`
- `NagataVerification.PointedMonoidScheme.IsSeparated.comp`
- `NagataVerification.PointedMonoidScheme.IsSeparated.baseChange`
- `NagataVerification.PointedMonoidScheme.IsSeparated.of_targetOpenCover`
- `NagataVerification.PointedMonoidScheme.OfFiniteType.comp`
- `NagataVerification.PointedMonoidScheme.OfFiniteType.baseChange`
- `NagataVerification.PointedMonoidScheme.OfFiniteType.of_targetOpenCover`
- `NagataVerification.PointedMonoidScheme.IsProper.comp`
- `NagataVerification.PointedMonoidScheme.IsProper.baseChange`
- `NagataVerification.PointedMonoidScheme.IsProper.of_targetOpenCover`
- `NagataVerification.PointedMonoidScheme.IsClosedImmersion.isProper`

</details>

### 3.11 — Finite type on quasi-compact opens

A quasi-compact open immersion is locally of finite type, and composition gives the stated result.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsOpenImmersion.locallyOfFiniteType`
- `NagataVerification.PointedMonoidScheme.OfFiniteType.comp_quasiCompact_open`

</details>

### 3.12 — Valuation monoids

IsValuationIn asks for an injective homomorphism and the stated totality condition. Its localization theorem verifies that the target is the fraction group, rather than assuming a larger unrelated group.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.IsValuationIn`
- `NagataVerification.IsValuationIn.localization`
- `NagataVerification.ValuationSubmonoid`
- `NagataVerification.ValuationSubmonoid.isValuationIn`

</details>

### 3.13 — Valuative diagrams and their lifts

The square and the two lift equalities are written in HasValuativeExistence. HasValuativeUniqueness uses two maps with the same composite and generic restriction.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.HasValuativeExistence`
- `NagataVerification.PointedMonoidScheme.HasValuativeUniqueness`

</details>

### 3.14 — Valuative tests are local on the target

Existence and uniqueness in the valuative criterion are equivalent to the corresponding conditions on every member of any specified target open cover, with arbitrary presentations of the pullback squares. The proof factors the valuation spectrum through an open containing its closed-point image.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.affine_factors_open`
- `NagataVerification.PointedMonoidScheme.factor_through_open`
- `NagataVerification.PointedMonoidScheme.HasValuativeExistence.baseChange`
- `NagataVerification.PointedMonoidScheme.valuativeExistence_iff_on_openCover`
- `NagataVerification.PointedMonoidScheme.valuativeUniqueness_iff_on_openCover`

</details>

### 3.15 — Valuative criteria

All three parts are covered, including universal closedness of the diagonal under quasi-separatedness. No converse from valuative uniqueness to separatedness is asserted.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.isUniversallyClosed_iff_valuativeExistence`
- `NagataVerification.PointedMonoidScheme.IsSeparated.hasValuativeUniqueness`
- `NagataVerification.PointedMonoidScheme.valuativeUniqueness_iff_universallyClosed_diagonal`
- `NagataVerification.PointedMonoidScheme.isProper_iff_valuativeExistence_of_separated`
- `NagataVerification.PointedMonoidScheme.IsProper.existsUnique_valuativeLift`

</details>

### 3.16 — The idempotent-double counterexample

The actual idempotent double is constructed. Its finite-type and quasi-separated properties, unique valuative lifts, failure of separatedness, and closed diagonal image are proved.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IdempotentDouble.idempotent_double_properties`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.exists_valuative_counterexample`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.exists_closed_diagonal_image_not_separated`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.exists_unique_valuative_lifts_not_proper`

</details>

### 3.17 — Properness of projective space

Properness is proved for finite-dimensional projective space over any pointed monoid scheme, and for morphisms locally admitting a closed immersion into it.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.ProjectiveSpace.projection_isProper`
- `NagataVerification.ProjectiveSpace.isProper_of_locally_projective`
- `NagataVerification.ProjectiveSpace.standardChart_cover`
- `NagataVerification.ProjectiveSpace.affineChart_transition`
- `NagataVerification.ProjectiveSpace.mProjProjection_isProper`
- `NagataVerification.ProjectiveSpace.isProper_of_locally_mProj`

</details>

### 3.18 — Realization and failure of reflection

The coordinate calculation and kernel witness are proved. The functorial realization is then identified with the finite fold, and the failure to reflect closed immersions and separatedness is proved for that actual functor.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IdempotentDouble.algebraEquivTriple`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.restrictPair_kernel_witness`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.foldCoordinates`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.realized_fold_finite`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.exists_realized_closed_not_closed`
- `NagataVerification.PointedMonoidScheme.IdempotentDouble.exists_absolute_finite_type_counterexample`

</details>

### 4.1 — Necessary conditions for compactification

The theorem has no quasi-compactness or quasi-separatedness hypothesis on the base, and includes quasi-compactness of the open immersion.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.separated_finiteType_of_compactification`

</details>

### 4.2 — Modifications preserving an open subscheme

The inductive predicate represents finite towers of blowups, each with a finite local presentation and unit ideal over the inverse image of the open. Isomorphic models over the base are allowed.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsModificationPreserving`
- `NagataVerification.PointedMonoidScheme.IsModificationPreserving.proper_and_isoOver`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.restrict_eq_unitIdeal_iff`
- `NagataVerification.PointedMonoidScheme.IsModificationPreserving.comp`

</details>

### 4.3 — Compactification of an affine source

The strengthened theorem returns the cartesian square, both closed immersions, the standard affine chart over the chosen affine base open, schematic density, quasi-compactness, and properness. The chart is identified by its image and its coordinate structure map.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.ProjectiveSpace.affine_projective_compactification`
- `NagataVerification.ProjectiveSpace.affine_mProj_compactification`
- `NagataVerification.PointedMonoidScheme.isPullback_schematic_closure`
- `NagataVerification.ProjectiveSpace.affine_projective_compactification_square`

</details>

### 4.4 — Universal property and charts of blowups

The coordinate description, cancellable chart generator, invertible extended ideal, universal property, properness, and isomorphism off the center are proved. The Rees comparison identifies the constructed blowup with the manuscript blowup.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.mem_blowupChart_iff`
- `NagataVerification.blowupChart_generator_cancellable`
- `NagataVerification.blowupChart_preserves_cancellation`
- `NagataVerification.AffineBlowupCover.blowup_invertible`
- `NagataVerification.AffineBlowupCover.blowup_terminal`
- `NagataVerification.exists_proper_blowup`
- `NagataVerification.ReesMonoid.mProjBlowupIso_over`
- `NagataVerification.AffineBlowupCover.isPullback_unitLocus`

</details>

### 4.5 — Properness of modifications

Every modification is proper and an isomorphism over the prescribed open. The blowup of the zero ideal on a nonempty affine scheme is formally shown to be empty; it is a modification preserving the empty open and is not surjective.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IsModificationPreserving.proper_and_isoOver`
- `NagataVerification.PointedMonoidScheme.emptyCenterBlowupCover_empty`
- `NagataVerification.PointedMonoidScheme.modification_not_surjective`

</details>

### 4.6 — Separation of boundary closures

BoundarySeparation uses the blowup of the join of the two ideals. Its fields record the finite defining ideals, properness, preservation of the open, disjoint vanishing sets, and their prescribed restrictions.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.dividedIdeal`
- `NagataVerification.dividedIdeal_eq_of_isUnit`
- `NagataVerification.dividedIdeal_generated`
- `NagataVerification.boundarySeparation_chart_divided_generators`
- `NagataVerification.boundarySeparation_chart_unitIdeal`
- `NagataVerification.boundarySeparation_chart_no_common_proper_ideal`
- `NagataVerification.vanishing_dividedIdeal_on_basicOpen`
- `NagataVerification.boundarySeparation_affine`
- `NagataVerification.boundarySeparation_closures_of_closed_extensions`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.exists_divided_ideals_of_invertible_join`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.exists_boundarySeparation`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.BoundarySeparation.disjoint_closures`

</details>

### 4.7 — Extension of ideals

Both extension inside a given quasi-coherent ideal and realization of the open as a unit locus have the stated quasi-compact and quasi-separated hypotheses. The extension theorem also controls the unit locus.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.IdealSheaf.exists_finite_unitLocus_eq`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.exists_finite_extension_affine`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.exists_extension_of_quasiCompact_open`
- `NagataVerification.PointedMonoidScheme.IdealSheaf.exists_finite_ideal_with_unitLocus`

</details>

### 4.8 — Construction using fractions

FractionChartsWitness records the positive exponents, the equation sb=t^m, injective intermediate maps, both specified blowup charts, and the principal cancellable pullbacks of the two ideals.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.monoid_fraction_charts`
- `NagataVerification.reesDegreeZeroEquivChart`
- `NagataVerification.monoid_fraction_charts_schemes`

</details>

### 4.9 — An open immersion after modification

The result constructs a finite modification, the strict transform as a schematic image, its open immersion, and the local cancellability condition. Properness and preservation of the open follow from the modification predicate.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.exists_open_strictTransform_modification`
- `NagataVerification.PointedMonoidScheme.exists_open_strictTransform_modification_of_open`

</details>

### 4.10 — Proper extension with a closed graph

The proper extension theorem includes both pullback squares and the closed immersion of the graph into the product, with all maps over the chosen base.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.exists_common_graph_closure`
- `NagataVerification.PointedMonoidScheme.exists_proper_extension`

</details>

### 4.11 — A dense open missing a valuative obstruction

The presentation, prime classification, ordinary density, restricted lifting, and failure of properness are proved. The coordinate algebra and irreducible-component calculation also cover the concluding realization comparison.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.DenseValuativeExample.presentation`
- `NagataVerification.PointedMonoidScheme.DenseValuativeExample.prime_classification`
- `NagataVerification.PointedMonoidScheme.DenseValuativeExample.dense`
- `NagataVerification.PointedMonoidScheme.DenseValuativeExample.restricted_valuative_existence`
- `NagataVerification.PointedMonoidScheme.DenseValuativeExample.not_proper`
- `NagataVerification.DenseValuativeRealization.coordinateEquiv`
- `NagataVerification.DenseValuativeRealization.irreducible_components`
- `NagataVerification.DenseValuativeRealization.closure_basicOpen`

</details>

### 4.12 — Density of the complement of a cancellable boundary

The affine specialization assertion, global density, and proper-open-isomorphism assertion are all proved. No quasi-compactness assumption is added.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.exists_generalization_away`
- `NagataVerification.dense_inequality_of_cancellable`
- `NagataVerification.PointedMonoidScheme.HasCancellableBoundary.exists_generalization`
- `NagataVerification.PointedMonoidScheme.HasCancellableBoundary.dense`
- `NagataVerification.PointedMonoidScheme.HasCancellableBoundary.isIso_of_proper`

</details>

### 4.13 — Properness tested on the boundary complement

The equivalence has the stated separation, finite type, and base hypotheses. The Lean theorem is slightly stronger: it does not require the chosen open to be quasi-compact.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.CongruencePoint.exists_valuation_of_specializes`
- `NagataVerification.PointedMonoidScheme.isProper_iff_valuativeExistenceOn`

</details>

### 4.14 — Strict transforms and common refinements

The extended-ideal blowup is the schematic image of the open, and the common refinement has modification maps to both original towers. The finite affine presentation and schematic-density assumptions match.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.schematicImage_blowup_of_extended_ideal`
- `NagataVerification.PointedMonoidScheme.IsModificationPreserving.exists_closed_transform`
- `NagataVerification.PointedMonoidScheme.IsStrictTransform.isModificationPreserving`
- `NagataVerification.PointedMonoidScheme.exists_common_schematicImage_modification`

</details>

### 4.15 — Isomorphism near a closure

The general inverse image f⁻¹(V), rather than a copy of V, is the source of the schematic image. The conclusion supplies a neighborhood of the ordinary closure on which the strict transform is an isomorphism.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.exists_isomorphism_near_closure`
- `NagataVerification.PointedMonoidScheme.exists_isomorphism_near_closure_of_open`

</details>

### 4.16 — Separated gluing

SeparatedGluing contains the two towers, compatible open immersions over S, a cover of the glued scheme, separatedness, finite type, and the local cancellable boundary condition.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.exists_separated_gluing`

</details>

### 4.17 — Binary compactification

BinaryCompactification quantifies over both quasi-compact opens and their compactifications. binaryCompactification proves it from precisely the base hypotheses, without a density assumption.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.BinaryGraphExtension.exists_separated_boundary`
- `NagataVerification.PointedMonoidScheme.BinaryGraphComparison.exists_disjoint_comparison`
- `NagataVerification.PointedMonoidScheme.BinaryGraphComparison.exists_prepared_compactification`
- `NagataVerification.PointedMonoidScheme.PreparedBinaryCompactification.hasCompactification`
- `NagataVerification.PointedMonoidScheme.binaryCompactification`

</details>

### 4.18 — Nagata compactification

The final theorem and its explicit restatement give all hypotheses and conclusions, including the quasi-compact open immersion and the cancellable element on every affine neighborhood.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.PointedMonoidScheme.nagata_compactification`
- `NagataVerification.PointedMonoidScheme.nagata_compactification_manuscript`

</details>

### 4.19 — Toric compactification

The code constructs completion and the toric open in rank one. The main compactification theorem also gives existence over F₁, but that is a different proof.

**Still to formalize.** Classification by fans and completion of arbitrary finite rational fans are not formalized. The rank-one construction does not cover the full fan argument of Remark 4.19.

<details>
<summary>Lean declarations</summary>

- `NagataVerification.RankOneFan.cone_classification`
- `NagataVerification.RankOneFan.subfan_of_completion`
- `NagataVerification.RankOneFan.complete`
- `NagataVerification.RankOneFan.intersection_isFace`
- `NagataVerification.RankOneFan.toricOpen_compactification`

</details>

<!-- comparison-details:end -->

## Keeping the comparison current

The [machine-readable record](../verification-status.json) stores the declarations and notes shown above, together with the manuscript labels and source fingerprints. The comparison refers to `nagata.tex` with SHA-256 `1197289f547192b5cec7b1c61ae7e28abf7ebddc56772fb94223587cb8b99ac1`.

After editing the manuscript, run `python3 scripts/update_inventory.py /path/to/nagata.tex`. This updates the numbering and identifies changed entries; changes of indentation and line wrapping are ignored. A changed assertion must then be compared with its Lean counterpart again. `python3 scripts/check_correspondence.py` checks the recorded source files and asks Lean to resolve every declaration in the table. These checks help keep the references accurate, but do not perform the mathematical comparison themselves.
