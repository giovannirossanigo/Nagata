import NagataVerification.Proposition3_10

set_option linter.style.header false

/-! # Quasi-compactness and quasi-separatedness of sources -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y S : PointedMonoidScheme.{u}}

/-- A quasi-compact open subset of a quasi-separated scheme has a quasi-compact inclusion. -/
theorem IsQuasiSeparatedScheme.isQuasiCompact_open (qs : IsQuasiSeparatedScheme Y) (j : X ⟶ Y)
    [hj : SheafedSpace.IsOpenImmersion j.val] (hc : IsCompact (Set.range j.val.hom.base)) :
    IsQuasiCompact j := by
  intro U hU cU
  rw [hj.base_open.isEmbedding.isCompact_iff, Set.image_preimage_eq_inter_range]
  exact qs.isCompact_inter hU cU hj.base_open.isOpen_range hc

theorem IsQuasiCompact.source {g : Y ⟶ S} (h : IsQuasiCompact g) (c : IsQuasiCompactScheme S) :
    IsQuasiCompactScheme Y := h Set.univ isOpen_univ c

open PointedMonoidSpectrum

/-- Affine-to-affine morphisms are quasi-compact, since inverse images of
affine opens are affine pushouts. -/
theorem isQuasiCompact_affineMap {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (k : A →*₀ B) : IsQuasiCompact (affineMap k) := by
  apply (isQuasiCompact_iff_affine_tests _).mpr
  intro C j hj
  let r := coordinateMap j.val
  have eq : affineMap r = j := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ j.property)
  have pb := affine_pushout_isPullback k r
  rw [eq] at pb
  rw [← (openPullback_properties pb).2]
  exact isCompact_range_affine _

/-- Every morphism from an affine pointed monoid scheme to a quasi-separated
scheme is quasi-compact. A nonempty affine factors through one affine target
chart, by the distinguished maximal point. -/
theorem IsQuasiSeparatedScheme.isQuasiCompact_fromAffine (qs : IsQuasiSeparatedScheme Y)
    {A : Type u} [CommMonoidWithZero A] (j : affine A ⟶ Y) : IsQuasiCompact j := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    intro U _ _
    have e : j.val.hom.base ⁻¹' U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p _ =>
      (spectrum_isEmpty_of_subsingleton (A := A)).false p
    rw [e]
    exact isCompact_empty
  | inr _ =>
    obtain ⟨B,i,hi,y,hy⟩ := exists_affineChart Y (j.val.hom.base maximalPoint)
    obtain ⟨t,ht⟩ := affine_factors_open j i ⟨y,hy⟩
    let k := coordinateMap t.val
    have eq : affineMap k = t := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ t.property)
    rw [← ht,← eq]
    exact (isQuasiCompact_affineMap k).comp (qs.isQuasiCompact_open i (isCompact_range_affine i))

/-- A quasi-separated morphism with quasi-separated target has
quasi-separated source. Test the diagonal on the product of two affine opens. -/
theorem IsQuasiSeparated.source {f : X ⟶ Y} (hf : IsQuasiSeparated f)
    (qs : IsQuasiSeparatedScheme Y) : IsQuasiSeparatedScheme X := by
  obtain ⟨_,hd⟩ := hf
  intro A B i j hi hj
  let g := i ≫ f
  let h := j ≫ f
  let sq := IsPullback.of_hasPullback f f
  let loc := IsPullback.of_hasPullback g h
  have idOpen : SheafedSpace.IsOpenImmersion (𝟙 Y : Y ⟶ Y).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 Y.toSheafedSpace))
  obtain ⟨m,hm,_,range⟩ := chartProduct_open sq i j (𝟙 Y) g h
    (Category.comp_id _).symm (Category.comp_id _).symm loc
  have compact : IsQuasiCompactScheme (pullback g h) :=
    ((qs.isQuasiCompact_fromAffine g).baseChange loc).source affineSpectrum_isCompact
  have c := hd (Set.range m.val.hom.base) hm.base_open.isOpen_range (by
    rw [← Set.image_univ]; exact compact.image m.val.hom.base.hom.continuous)
  rw [range,Set.preimage_inter] at c
  have one (x : X.toSheafedSpace) :
      (pullback.fst f f).val.hom.base ((pullback.diagonal f).val.hom.base x) = x :=
    congrArg (fun m : X ⟶ X => m.val.hom.base x) (pullback.diagonal_fst f)
  have two (x : X.toSheafedSpace) :
      (pullback.snd f f).val.hom.base ((pullback.diagonal f).val.hom.base x) = x :=
    congrArg (fun m : X ⟶ X => m.val.hom.base x) (pullback.diagonal_snd f)
  convert c using 1
  ext x
  change _ ↔ (_ ∈ Set.range i.val.hom.base ∧ _ ∈ Set.range j.val.hom.base)
  rw [one,two]
  rfl

end NagataVerification.PointedMonoidScheme
