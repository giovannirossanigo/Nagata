import NagataVerification.Lemma4_6
import NagataVerification.Lemma4_7Geometry
import NagataVerification.Definition4_2
import NagataVerification.Definition2_18Geometry
import NagataVerification.Construction2_20Gluing
import NagataVerification.Remark2_22

set_option linter.style.header false

/-! # Extending the chart blowups in Proposition 4.8

A finite affine blowup center that is the unit ideal on the overlap with a
specified quasi-compact open extends to a global center preserving that open.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum Opposite

universe u
variable {Y : PointedMonoidScheme.{u}} {A : Type u} [CommMonoidWithZero A]

private theorem one_on_unit_locus (J : IdealSheaf Y) (V : Opens Y.toSheafedSpace)
    (h : V ≤ J.unitLocus) : 1 ∈ J.sections V := by
  apply J.locality
  intro x
  obtain ⟨T, hx, ht⟩ := h x.property
  refine ⟨V ⊓ T, inf_le_left, ⟨x.property, hx⟩, ?_⟩
  have ht' := J.restriction_mem (show V ⊓ T ≤ T from inf_le_right) 1 ht
  simpa only [map_one] using ht'

/-- A finite ideal on a quasi-compact open extends over a quasi-compact
quasi-separated base, remaining the unit ideal on a second quasi-compact open. -/
theorem exists_extended_open_center {X : PointedMonoidScheme.{u}} (qc : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (U : Opens Y.toSheafedSpace) (hU : IsCompact U.carrier)
    (i : X ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val] (cX : IsQuasiCompactScheme X)
    (J : IdealSheaf X) (hJ : J.HasFiniteAffinePresentations)
    (unit : (Opens.map i.val.hom.base).obj U ≤ J.unitLocus) :
    ∃ I : IdealSheaf Y, I.HasFiniteAffinePresentations ∧ I.extend i = J ∧ U ≤ I.unitLocus := by
  let K := J.contract i
  let V : Opens Y.toSheafedSpace := ⟨Set.range i.val.hom.base, hi.base_open.isOpen_range⟩
  let W := U ⊔ V
  let incl := Y.ofRestrict W
  have onChart : K.extend i = J := IdealSheaf.extend_contract_open i J
  have onU : U ≤ K.unitLocus := by
    intro x hx
    refine ⟨U, hx, ?_⟩
    apply (J.mem_contract_iff i U 1).mpr
    have h := one_on_unit_locus J _ unit
    simpa only [map_one] using h
  have eqU : K.restrict U = (IdealSheaf.unitIdeal Y).restrict U :=
    (K.restrict_eq_unitIdeal_iff U).mpr onU
  have subW : Set.range i.val.hom.base ⊆ Set.range incl.val.hom.base := by
    intro x hx
    exact ⟨⟨x, Or.inr hx⟩, rfl⟩
  obtain ⟨a, ha, fac⟩ := IsOpenImmersion.factor_through (j := incl) (f := i) subW
  have finite : (K.restrict W).HasFiniteAffinePresentations := by
    intro x
    rcases x.property with h | h
    · obtain ⟨B, m, hm, hx, sub⟩ := exists_affine_in_open (Y.restrict W)
        (incl.val.hom.base ⁻¹' U.carrier) (U.isOpen.preimage incl.val.hom.base.hom.continuous) x h
      refine ⟨B, m, {1}, hm, hx, Set.finite_singleton _, ?_⟩
      rw [← IdealSheaf.extend_ofRestrict, ← IdealSheaf.extend_comp]
      change K.extend (m ≫ incl) = _
      rw [IdealSheaf.extend_eq_of_restrict U eqU (m ≫ incl)
        (by rintro _ ⟨z, rfl⟩; exact sub ⟨z, rfl⟩)]
      exact IdealSheaf.unitIdeal_extend_affine _
    · obtain ⟨y, hy⟩ := h
      obtain ⟨B, b, S, hb, ⟨z, hz⟩, hS, hbi⟩ := hJ y
      refine ⟨B, b ≫ a, S, inferInstanceAs (SheafedSpace.IsOpenImmersion (b.val ≫ a.val)),
        ⟨z, ?_⟩, hS, ?_⟩
      · apply Subtype.ext
        exact (congrArg (fun q : X ⟶ Y => q.val.hom.base (b.val.hom.base z)) fac).trans
          ((congrArg i.val.hom.base hz).trans hy)
      · rw [← IdealSheaf.extend_ofRestrict, ← IdealSheaf.extend_comp]
        change K.extend ((b ≫ a) ≫ incl) = _
        rw [Category.assoc, fac, IdealSheaf.extend_comp, onChart, hbi]
  have ci : IsCompact (Set.range i.val.hom.base) := by
    rw [← Set.image_univ]
    exact cX.image i.val.hom.base.hom.continuous
  have compactW : IsCompact W.carrier := hU.union ci
  have unFin : (IdealSheaf.unitIdeal Y).HasFiniteAffinePresentations :=
    IdealSheaf.unitIdeal_hasFiniteAffinePresentations
  obtain ⟨I, _, fin, agree, _⟩ := IdealSheaf.exists_extension_of_quasiCompact_open qc qs W compactW
    (IdealSheaf.unitIdeal Y) unFin.isQuasiCoherent _ finite (fun _ _ _ => trivial)
  refine ⟨I, fin, (IdealSheaf.extend_eq_of_restrict W agree i (fun _ hx => Or.inr hx)).trans onChart, ?_⟩
  intro y hy
  let z : W := ⟨y, Or.inl hy⟩
  apply (IdealSheaf.mem_unitLocus_restrict_iff I W z).mp
  rw [agree]
  exact (IdealSheaf.mem_unitLocus_restrict_iff K W z).mpr (onU hy)

/-- The case of a finite set of generators specified on one affine chart. -/
theorem exists_extended_chart_center (qc : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (U : Opens Y.toSheafedSpace) (hU : IsCompact U.carrier)
    (i : affine A ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val]
    (S : Set A) (hS : S.Finite)
    (unit : (Opens.map i.val.hom.base).obj U ≤ (IdealSheaf.affineGenerated S).unitLocus) :
    ∃ I : IdealSheaf Y, I.HasFiniteAffinePresentations ∧ I.extend i = IdealSheaf.affineGenerated S ∧
      U ≤ I.unitLocus := by
  apply exists_extended_open_center qc qs U hU i affineSpectrum_isCompact _ _ unit
  intro x
  exact ⟨.of A, 𝟙 _, S, inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine A).toSheafedSpace)),
    ⟨x, rfl⟩, hS, IdealSheaf.extend_id _⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum

universe u
variable {Y : PointedMonoidScheme.{u}} {A : Type u} [CommMonoidWithZero A]

/-- Globalizing one blowup of a chosen affine chart gives the original affine
blowup as a Cartesian open subscheme and preserves the specified open of the base. -/
theorem exists_blowup_extending_chart (qc : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (U : Opens Y.toSheafedSpace) (hU : IsCompact U.carrier)
    (i : affine A ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val]
    (S : Set A) (hS : S.Finite)
    (unit : (Opens.map i.val.hom.base).obj U ≤ (IdealSheaf.affineGenerated S).unitLocus) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (j : affineBaseBlowup S ⟶ Z),
      IsModificationPreserving U p ∧ SheafedSpace.IsOpenImmersion j.val ∧
        IsPullback j (affineBaseBlowupMap S) p i := by
  obtain ⟨I, hI, hiI, huI⟩ := exists_extended_chart_center qc qs U hU i S hS unit
  obtain ⟨D, hf, _, _⟩ := exists_blowup_of_finite_affine_presentations I hI
  let coord : Option D.index → PointedCommMonCat.{u}
    | none => .of A
    | some k => D.coord k
  let incl : ∀ k, affine (coord k) ⟶ Y
    | none => i
    | some k => D.incl k
  let gen : ∀ k, Set (coord k)
    | none => S
    | some k => D.generators k
  let E : AffineBlowupCover I := {
    index := Option D.index
    coord := coord
    incl := incl
    isOpen := fun | none => hi | some k => D.isOpen k
    covers := by
      intro x
      obtain ⟨k, hx⟩ := D.covers x
      exact ⟨some k, hx⟩
    generators := gen
    presents := fun | none => hiI | some k => D.presents k }
  have finite (k : E.index) : (E.generators k).Finite := by
    cases k with
    | none => exact hS
    | some k => exact hf k
  have tower : IsModificationPreserving U E.blowupMap := by
    simpa only [Category.comp_id] using (IsModificationPreserving.id (W := U)).blowup E finite huI
  exact ⟨E.blowup, E.blowupMap, E.inclusion none, tower, E.inclusion_open none, E.isPullback none⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum

universe u
variable {Y : PointedMonoidScheme.{u}} {A B : Type u}
variable [CommMonoidWithZero A] [CommMonoidWithZero B]

private theorem basicOpen_le_unitLocus_of_pow_mem {R : Type u} [CommMonoidWithZero R]
    (S : Set R) (t : R) (n : ℕ) (hn : t ^ n ∈ S) (p : PointedMonoidSpectrum R)
    (hp : p ∈ basicOpen t) : p ∈ (IdealSheaf.affineGenerated S).unitLocus := by
  by_contra hu
  have h := (IdealSheaf.mem_vanishingLocus_affineGenerated S p).mp hu hn
  exact (avoids_powers_iff p t).mpr hp ⟨t ^ n, n, rfl⟩ h

private theorem affineMap_composition {C : Type u} [CommMonoidWithZero C]
    (f : A →*₀ B) (g : B →*₀ C) : affineMap (g.comp f) = affineMap g ≫ affineMap f :=
  Subtype.ext (affineSheafedSpaceMap_comp f g)

/-- The two fraction charts give genuine global modifications: after extending
their two centers, the original affine source is an open of the second blowup
over the original ambient scheme. -/
theorem exists_fraction_chart_modification_of_equiv (qc : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (U : Opens Y.toSheafedSpace) (hU : IsCompact U.carrier)
    (i : affine A ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val]
    (g : A →*₀ B) (t s : A) (hD : i.val.hom.base ⁻¹' U.carrier = basicOpen t)
    (e : Localization.Away (g t) ≃* Localization.Away (t * s))
    (he : ∀ a, e (Localization.Away.monoidOf (g t) (g a)) = Localization.Away.monoidOf (t * s) a)
    (htA : IsLeftRegular t) (htB : IsLeftRegular (g t)) (fg : MonoidFiniteType g) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (j : affine B ⟶ Z),
      IsModificationPreserving U p ∧ SheafedSpace.IsOpenImmersion j.val ∧ j ≫ p = affineMap g ≫ i := by
  obtain ⟨w, ⟨j₁, hj₁, _, fac₁⟩, ⟨j₂, hj₂, _, fac₂⟩⟩ :=
    monoid_fraction_charts_schemes g t s (Localization.Away.monoidOf s)
      (Localization.Away.monoidOf (t * s)) (Localization.Away.monoidOf (g t)) e he
      (fun _ _ h => htA h) (fun _ _ h => htB h) fg
  let S₁ : Set A := {t ^ w.m, s}
  let S₂ : Set w.P := insert ((w.coefficient t) ^ w.N) (Set.range w.numerators)
  obtain ⟨Z₁, p, k₁, mod₁, open₁, sq₁⟩ := exists_blowup_extending_chart qc qs U hU i S₁
    ((Set.finite_singleton s).insert _) (by
      intro v hv
      apply basicOpen_le_unitLocus_of_pow_mem S₁ t w.m (Set.mem_insert _ _)
      exact hD ▸ hv)
  let b := j₁ ≫ k₁
  have bo : SheafedSpace.IsOpenImmersion b.val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (j₁.val ≫ k₁.val))
  have bp : b ≫ p = affineMap w.coefficient ≫ i := by
    change (j₁ ≫ k₁) ≫ p = _
    rw [Category.assoc, sq₁.w, ← Category.assoc, fac₁]
  let V := (Opens.map p.val.hom.base).obj U
  have proper := mod₁.proper_and_isoOver.1
  have cV : IsCompact V.carrier := proper.2.1.2 _ U.isOpen hU
  have hDV : b.val.hom.base ⁻¹' V.carrier = basicOpen (w.coefficient t) := by
    change (b ≫ p).val.hom.base ⁻¹' U.carrier = _
    rw [bp]
    change comap w.coefficient ⁻¹' (i.val.hom.base ⁻¹' U.carrier) = _
    exact (congrArg (Set.preimage (comap w.coefficient)) hD).trans (comap_preimage_basicOpen _ _)
  obtain ⟨Z₂, q, k₂, mod₂, open₂, sq₂⟩ := exists_blowup_extending_chart
    (proper.2.1.2.source qc) (proper.1.isQuasiSeparated.source qs) V cV b S₂
    ((Set.finite_range _).insert _) (by
      intro v hv
      apply basicOpen_le_unitLocus_of_pow_mem S₂ (w.coefficient t) w.N (Set.mem_insert _ _)
      exact hDV ▸ hv)
  have compAlg : w.inclusion.comp w.coefficient = g := MonoidWithZeroHom.ext w.coefficient_compatibility
  refine ⟨Z₂, q ≫ p, j₂ ≫ k₂, mod₁.comp mod₂,
    inferInstanceAs (SheafedSpace.IsOpenImmersion (j₂.val ≫ k₂.val)), ?_⟩
  rw [← Category.assoc, Category.assoc j₂ k₂ q, sq₂.w, ← Category.assoc j₂ _, fac₂,
    Category.assoc, bp, ← Category.assoc, ← affineMap_composition, compAlg]

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum

universe u
variable {Y : PointedMonoidScheme.{u}} {A B : Type u}
variable [CommMonoidWithZero A] [CommMonoidWithZero B]

private abbrev awayHom {R : Type u} [CommMonoidWithZero R] (t : R) :
    R →*₀ Localization.Away t := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)

private theorem open_range_principal_allow_empty {C : Type u} [CommMonoidWithZero C]
    (f : affine C ⟶ affine A) [hf : SheafedSpace.IsOpenImmersion f.val] :
    ∃ s : A, Set.range f.val.hom.base = basicOpen s := by
  cases subsingleton_or_nontrivial C with
  | inl _ =>
    refine ⟨0, ?_⟩
    rw [basicOpen_zero]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨x, rfl⟩
    exact (spectrum_isEmpty_of_subsingleton (A := C)).false x
  | inr _ =>
    exact open_range_eq_basicOpen _ f.val.hom.base.hom.continuous hf.base_open.isOpen_range

/-- If the localized affine chart maps openly into the base, the fraction
monoid is the principal localization at a product with the boundary generator.
The statement includes the empty localized chart. -/
theorem exists_localization_equiv_of_open_chart (g : A →*₀ B) (t : A)
    (ho : SheafedSpace.IsOpenImmersion
      (affineMap (awayHom (g t)) ≫ affineMap g).val) :
    ∃ (s : A) (e : Localization.Away (g t) ≃* Localization.Away (t * s)),
      ∀ a, e (Localization.Away.monoidOf (g t) (g a)) = Localization.Away.monoidOf (t * s) a := by
  let M := Localization.Away (g t)
  let k := (awayHom (g t)).comp g
  let h := affineMap (awayHom (g t)) ≫ affineMap g
  have kh : affineMap k = h := affineMap_composition _ _
  obtain ⟨s, hs⟩ := open_range_principal_allow_empty h
  let L := Localization.Away (t * s)
  let a := awayHom (t * s)
  let o := affineMap a
  have hop : SheafedSpace.IsOpenImmersion o.val :=
    principalLocalization_isOpenImmersion _ (Localization.Away.monoidOf (t * s))
  have oR : Set.range o.val.hom.base = basicOpen (t * s) :=
    principalLocalization_range _ (Localization.Away.monoidOf (t * s))
  have hsub : Set.range h.val.hom.base ⊆ basicOpen t := by
    rintro _ ⟨x, rfl⟩
    exact (principalLocalization_range _ (Localization.Away.monoidOf (g t))).le ⟨x, rfl⟩
  have rangeEq : Set.range h.val.hom.base = Set.range o.val.hom.base := by
    rw [oR, basicOpen_mul, ← hs]
    exact (Set.inter_eq_right.mpr hsub).symm
  obtain ⟨v, hv⟩ := factor_through_open h o rangeEq.ge
  obtain ⟨w, hw⟩ := factor_through_open o h rangeEq.le
  have vw : v ≫ w = 𝟙 _ := (cancel_mono o).mp (by rw [Category.assoc, hw, hv, Category.id_comp])
  have wv : w ≫ v = 𝟙 _ := (cancel_mono h).mp (by rw [Category.assoc, hv, hw, Category.id_comp])
  let f : M →*₀ L := coordinateMap v.val
  let f' : L →*₀ M := coordinateMap w.val
  have fv : affineMap f = v := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ v.property)
  have fw : affineMap f' = w := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ w.property)
  have c₁ : f.comp f' = MonoidWithZeroHom.id L := by
    apply affineSheafedSpaceMap_injective
    change (affineMap (f.comp f')).val = _
    rw [affineMap_composition, fv, fw, vw]
    exact affineSheafedSpaceMap_id.symm
  have c₂ : f'.comp f = MonoidWithZeroHom.id M := by
    apply affineSheafedSpaceMap_injective
    change (affineMap (f'.comp f)).val = _
    rw [affineMap_composition, fw, fv, wv]
    exact affineSheafedSpaceMap_id.symm
  let e : M ≃* L := {
    f.toMonoidHom with
    invFun := f'
    left_inv := fun x => DFunLike.congr_fun c₂ x
    right_inv := fun x => DFunLike.congr_fun c₁ x }
  have base : f.comp k = a := by
    apply affineSheafedSpaceMap_injective
    change (affineMap (f.comp k)).val = _
    rw [affineMap_composition, fv, kh, hv]
    rfl
  exact ⟨s, e, fun x => DFunLike.congr_fun base x⟩

/-- The chartwise construction in Proposition 4.8, starting solely from the
open immersion on the boundary complement and the two cancellation hypotheses. -/
theorem exists_open_chart_modification (qc : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (U : Opens Y.toSheafedSpace) (hU : IsCompact U.carrier)
    (i : affine A ⟶ Y) [hi : SheafedSpace.IsOpenImmersion i.val]
    (g : A →*₀ B) (t : A) (hD : i.val.hom.base ⁻¹' U.carrier = basicOpen t)
    (htA : IsLeftRegular t) (htB : IsLeftRegular (g t)) (fg : MonoidFiniteType g)
    (ho : SheafedSpace.IsOpenImmersion
      (affineMap (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf (g t))) ≫ affineMap g).val) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (j : affine B ⟶ Z),
      IsModificationPreserving U p ∧ SheafedSpace.IsOpenImmersion j.val ∧ j ≫ p = affineMap g ≫ i := by
  obtain ⟨s, e, he⟩ := exists_localization_equiv_of_open_chart g t ho
  exact exists_fraction_chart_modification_of_equiv qc qs U hU i g t s hD e he htA htB fg

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum Opposite

universe u
variable {X Y : PointedMonoidScheme.{u}} {A B : Type u}
variable [CommMonoidWithZero A] [CommMonoidWithZero B]

private theorem injective_coordinates_of_schematic_dominance {R P : Type u}
    [CommMonoidWithZero R] [CommMonoidWithZero P] {f : R →*₀ P}
    (hf : InjectiveOnSections (affineMap f)) : Function.Injective f := by
  intro x y e
  apply coefficientSection_top_bijective.injective
  apply hf ⊤
  change affineSectionMap f ⊤ _ = affineSectionMap f ⊤ _
  simp only [affineSectionMap_coefficient, e]

/-- In a chart of a schematically dense open on which the map is an
isomorphism, the boundary denominator is cancellable and the localized
source chart is an open of the target chart. -/
theorem dense_chart_restriction (U : Opens Y.toSheafedSpace) (f : X ⟶ Y)
    (j : Y.restrict U ⟶ X) (sq : IsPullback j (𝟙 _) f (Y.ofRestrict U))
    (dense : InjectiveOnSections j)
    (b : affine B ⟶ X) (i : affine A ⟶ Y) [hb : SheafedSpace.IsOpenImmersion b.val]
    [hi : SheafedSpace.IsOpenImmersion i.val] (g : A →*₀ B) (fac : b ≫ f = affineMap g ≫ i)
    (t : A) (hD : i.val.hom.base ⁻¹' U.carrier = basicOpen t) :
    IsLeftRegular (g t) ∧ SheafedSpace.IsOpenImmersion (affineMap (awayHom (g t)) ≫ affineMap g).val := by
  let l := affineMap (awayHom (g t))
  have lo : SheafedSpace.IsOpenImmersion l.val :=
    principalLocalization_isOpenImmersion _ (Localization.Away.monoidOf (g t))
  have lob : SheafedSpace.IsOpenImmersion (l ≫ b).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (l.val ≫ b.val))
  obtain ⟨hj, rangej⟩ := openPullback_properties sq
  have rangeU : Set.range (Y.ofRestrict U).val.hom.base = U.carrier := Subtype.range_coe
  have rangeL : Set.range l.val.hom.base = b.val.hom.base ⁻¹' Set.range j.val.hom.base := by
    rw [rangej,rangeU]
    change Set.range l.val.hom.base = (b ≫ f).val.hom.base ⁻¹' U.carrier
    rw [fac]
    exact (principalLocalization_range _ (Localization.Away.monoidOf (g t))).trans
      ((congrArg (Set.preimage (comap g)) hD).trans (comap_preimage_basicOpen g t)).symm
  have sub : Set.range (l ≫ b).val.hom.base ⊆ Set.range j.val.hom.base := by
    rintro _ ⟨x,rfl⟩
    exact rangeL.le ⟨x,rfl⟩
  obtain ⟨m, hm, mf⟩ := IsOpenImmersion.factor_through (j := j) (f := l ≫ b) sub
  have large := isPullback_of_open_range mf.symm rangeL
  have inj : Function.Injective (awayHom (g t)) :=
    injective_coordinates_of_schematic_dominance (dense.restrict_open large.flip)
  have hjf : j ≫ f = Y.ofRestrict U := by simpa only [Category.id_comp] using sq.w
  have em : (l ≫ affineMap g) ≫ i = m ≫ Y.ofRestrict U := by
    rw [Category.assoc, ← fac, ← Category.assoc, ← mf, Category.assoc, hjf]
  have ho : SheafedSpace.IsOpenImmersion ((l ≫ affineMap g) ≫ i).val := em ▸
    inferInstanceAs (SheafedSpace.IsOpenImmersion (m.val ≫ (Y.ofRestrict U).val))
  obtain ⟨r, hr, rf⟩ := IsOpenImmersion.factor_through (j := i) (f := (l ≫ affineMap g) ≫ i)
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  refine ⟨?_, (cancel_mono i).mp rf ▸ hr⟩
  exact fun _ _ e => (localizationMap_injective_iff_cancellable _ (Localization.Away.monoidOf (g t))).mp inj _ _ e

/-- After the preliminary boundary modification and schematic image, finitely
many affine opens cover the source and each lifts openly to an actual finite
blowup tower of the common base preserving the dense open. -/
theorem exists_finite_open_chart_modifications (qc : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (U : Opens Y.toSheafedSpace) (hU : IsCompact U.carrier)
    (boundary : HasCancellableBoundary Y U) (f : X ⟶ Y) (hf : OfFiniteType f)
    (j : Y.restrict U ⟶ X) (sq : IsPullback j (𝟙 _) f (Y.ofRestrict U))
    (dense : InjectiveOnSections j) :
    ∃ (ι : Type u) (_ : Fintype ι) (B : ι → PointedCommMonCat.{u}) (b : ∀ i, affine (B i) ⟶ X)
      (Z : ι → PointedMonoidScheme.{u}) (p : ∀ i, Z i ⟶ Y) (l : ∀ i, affine (B i) ⟶ Z i),
      (∀ i, SheafedSpace.IsOpenImmersion (b i).val) ∧
      (∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (b i).val.hom.base) ∧
      (∀ i, IsModificationPreserving U (p i)) ∧
      (∀ i, SheafedSpace.IsOpenImmersion (l i).val) ∧ (∀ i, l i ≫ p i = b i ≫ f) := by
  classical
  choose A B b i g hb hi hit fac fg using hf.1
  have make (x : X.toSheafedSpace) : ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y)
      (l : affine (B x) ⟶ Z), IsModificationPreserving U p ∧
        SheafedSpace.IsOpenImmersion l.val ∧ l ≫ p = b x ≫ f := by
    obtain ⟨t, ht, e⟩ := boundary.on_affine_open (i x)
    obtain ⟨reg, ho⟩ := dense_chart_restriction U f j sq dense (b x) (i x) (g x) (fac x) t e
    obtain ⟨Z,p,l,modif,hl,over⟩ := exists_open_chart_modification qc qs U hU (i x) (g x) t e
      ht reg (fg x) ho
    exact ⟨Z,p,l,modif,hl,over.trans (fac x).symm⟩
  choose Z p l hp hl over using make
  obtain ⟨s, cover⟩ := (hf.2.source qc).elim_finite_subcover (fun x => Set.range (b x).val.hom.base)
    (fun x => (hb x).base_open.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨x,hit x⟩)
  refine ⟨s, inferInstance, fun x => B x, fun x => b x, fun x => Z x, fun x => p x, fun x => l x,
    fun x => hb x, ?_, fun x => hp x, fun x => hl x, fun x => over x⟩
  intro x
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ x))
  obtain ⟨ys,hxy⟩ := Set.mem_iUnion.mp hy
  exact ⟨⟨y,ys⟩,hxy⟩

end NagataVerification.PointedMonoidScheme
