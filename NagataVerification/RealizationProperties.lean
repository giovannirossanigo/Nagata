import NagataVerification.RealizationOpen
import NagataVerification.RealizationAffineProperties
import NagataVerification.Proposition3_10

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Realization of open pullbacks and morphisms of finite type

The contraction of prime ideals to monoid ideals detects the image of every
realized open immersion. In particular the realization of a quasi-compact
open subset is quasi-compact, by a finite cover by affine charts.
-/

namespace NagataVerification.Realization

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open PointedMonoidScheme PointedMonoidSpectrum
universe u
variable (k : Type u) [CommRing k]
variable {X Y V P : PointedMonoidScheme.{u}}

theorem fromAffine_range_iff {A : PointedCommMonCat.{u}} [Nontrivial A]
    (o : affine A ⟶ X) [ho : SheafedSpace.IsOpenImmersion o.val] (x : realize k X) :
    x ∈ Set.range (fromAffine k o) ↔ support k x ∈ Set.range o.val.hom.base := by
  obtain ⟨i,g,fac⟩ := exists_chart_factor o
  obtain ⟨v, hv, hvo⟩ := IsOpenImmersion.factor_through (j := i.ι) (f := o) (by
    rw [← fac]
    rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩)
  have eg : g = v := (cancel_mono i.ι).mp (fac.trans hvo.symm)
  have : SheafedSpace.IsOpenImmersion g.val := eg ▸ hv
  have hg := (affine_open k g).2
  rw [fromAffine_eq k o i g fac]
  constructor
  · rintro ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply, support_chart, center_naturality]
    exact ⟨center k z, congrArg (fun m => (m : affine A ⟶ X).val.hom.base (center k z)) fac.symm⟩
  · rintro ⟨z, hz⟩
    have hi : support k x ∈ i.val := (i.mem_iff _).mpr ⟨g.val.hom.base z,
      (congrArg (fun m => (m : affine A ⟶ X).val.hom.base z) fac).trans hz⟩
    obtain ⟨y, rfl⟩ := (chart_range_iff k i x).mpr hi
    rw [support_chart] at hz
    have hy : y ∈ Set.range (aff k g) := by
      rw [hg]
      refine ⟨z, i.presentation.isOpen.base_open.injective ?_⟩
      exact (congrArg (fun m => (m : affine A ⟶ X).val.hom.base z) fac).trans hz
    obtain ⟨t, rfl⟩ := hy
    exact ⟨t, rfl⟩

/-- Contraction detects the image of any realized open immersion. -/
theorem realizeMap_range_iff (o : X ⟶ Y) [ho : SheafedSpace.IsOpenImmersion o.val]
    (y : realize k Y) : y ∈ Set.range (realizeMap k o) ↔ support k y ∈ Set.range o.val.hom.base := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨support k x, (support_naturality k o x).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i,hi,_⟩ := Chart.exists_inside (⊤ : Opens X.toSheafedSpace) x trivial
    obtain ⟨z, rfl⟩ := (i.mem_iff x).mp hi
    have : SheafedSpace.IsOpenImmersion (i.ι ≫ o).val :=
      inferInstanceAs (SheafedSpace.IsOpenImmersion (i.ι.val ≫ o.val))
    obtain ⟨p,hp⟩ := (fromAffine_range_iff k (i.ι ≫ o) y).mpr ⟨z,hx⟩
    exact ⟨chartι k i p,
      (congrArg (fun m : affineScheme k i.alg ⟶ realize k Y => m p) (realizeMap_chart k o i)).trans hp⟩

/-- Realization preserves the scheme structure of inverse images of opens. -/
theorem realizeMap_openPullback {f : X ⟶ Y} {o : V ⟶ Y} {i : P ⟶ X} {g : P ⟶ V}
    [SheafedSpace.IsOpenImmersion o.val] (sq : IsPullback i g f o) :
    IsPullback (realizeMap k i) (realizeMap k g) (realizeMap k f) (realizeMap k o) := by
  obtain ⟨oi,hr⟩ := openPullback_properties sq
  have := realizeMap_isOpenImmersion k i
  have := realizeMap_isOpenImmersion k o
  apply IsPullback.flip
  apply AlgebraicGeometry.IsOpenImmersion.isPullback
  · exact ((functor k).map_comp i f).symm.trans
      (((congrArg ((functor k).map) sq.w)).trans ((functor k).map_comp g o))
  · ext x
    change realizeMap k f x ∈ Set.range (realizeMap k o) ↔ x ∈ Set.range (realizeMap k i)
    rw [realizeMap_range_iff, realizeMap_range_iff, support_naturality, hr]
    rfl

/-- The inverse image under support of any quasi-compact open is compact. -/
theorem isCompact_support_preimage (U : Opens X.toSheafedSpace) (hU : IsCompact U.carrier) :
    IsCompact (support k ⁻¹' U.carrier : Set (realize k X)) := by
  classical
  choose j mem sub using fun x : U => Chart.exists_inside U x.val x.property
  obtain ⟨s,hs⟩ := hU.elim_finite_subcover (fun x => (j x).val.carrier)
    (fun x => (j x).val.isOpen) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, mem _⟩)
  have e : support k ⁻¹' U.carrier = ⋃ x ∈ s, Set.range (chartι k (j x)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, chart_range_iff]
    constructor
    · intro h
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs h)
      obtain ⟨hxs,hm⟩ := Set.mem_iUnion.mp hx
      exact ⟨x,hxs,hm⟩
    · exact fun ⟨x,_,hx⟩ => sub x hx
  rw [e]
  apply s.finite_toSet.isCompact_biUnion
  intro x _
  rw [← Set.image_univ]
  exact isCompact_univ.image (chartι k (j x)).continuous

/-- Quasi-compact monoid-scheme maps realize to quasi-compact ordinary scheme maps. -/
theorem realizeMap_quasiCompact (f : X ⟶ Y) (h : PointedMonoidScheme.IsQuasiCompact f) :
    AlgebraicGeometry.QuasiCompact (realizeMap k f) := by
  let F := realizeMap k f
  let U := Scheme.IsLocallyDirected.openCover (chartDiagram k Y)
  have : ∀ i : U.I₀, AlgebraicGeometry.IsAffine (U.X i) := fun i =>
    inferInstanceAs (AlgebraicGeometry.IsAffine (affineScheme k i.alg))
  apply (HasAffineProperty.iff_of_openCover (P := @QuasiCompact) U).mpr
  intro i
  change CompactSpace (pullback F (chartι k i) : Scheme.{u})
  rw [← isCompact_univ_iff]
  apply (pullback.fst F (chartι k i)).isOpenEmbedding.isEmbedding.isCompact_iff.mpr
  rw [Set.image_univ, AlgebraicGeometry.IsOpenImmersion.range_pullbackFst]
  let W : Opens X.toSheafedSpace := (Opens.map f.val.hom.base).obj i.val
  have eq : F ⁻¹' Set.range (chartι k i) = support k ⁻¹' W.carrier := by
    ext x
    change realizeMap k f x ∈ Set.range (chartι k i) ↔ _
    rw [chart_range_iff, support_naturality]
    rfl
  change IsCompact (F ⁻¹' Set.range (chartι k i))
  rw [eq]
  apply isCompact_support_preimage
  apply h _ i.val.isOpen
  rw [← i.presentation.range_eq, ← Set.image_univ]
  exact affineSpectrum_isCompact.image i.ι.val.hom.base.hom.continuous

/-- The local finite generation condition is preserved on all charts. -/
theorem realizeMap_locallyOfFiniteType (f : X ⟶ Y) (h : PointedMonoidScheme.LocallyOfFiniteType f) :
    AlgebraicGeometry.LocallyOfFiniteType (realizeMap k f) := by
  let U := Scheme.IsLocallyDirected.openCover (chartDiagram k X)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.LocallyOfFiniteType) U).mpr
  intro i
  change AlgebraicGeometry.LocallyOfFiniteType (chartι k i ≫ realizeMap k f)
  obtain ⟨j,g,fac⟩ := exists_chart_factor (i.ι ≫ f)
  let q := coordinateMap g.val
  have eq : affineMap q = g := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ g.property)
  have ft := h.affine_pair i.ι j.ι q (by rw [eq, fac])
  rw [realizeMap_chart, fromAffine_eq k _ j g fac, ← eq, aff_affineMap]
  have := (PointedMonoidAlgebra.specMap_finiteType k q ft).1
  infer_instance

/-- Preservation of finite type in the paper's sense, including quasi-compactness. -/
theorem realizeMap_ofFiniteType (f : X ⟶ Y) (h : PointedMonoidScheme.OfFiniteType f) :
    AlgebraicGeometry.LocallyOfFiniteType (realizeMap k f) ∧ QuasiCompact (realizeMap k f) :=
  ⟨realizeMap_locallyOfFiniteType k f h.1, realizeMap_quasiCompact k f h.2⟩

end NagataVerification.Realization

namespace NagataVerification.Realization

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open PointedMonoidScheme PointedMonoidSpectrum
universe u
variable (k : Type u) [CommRing k]
variable {X Y : PointedMonoidScheme.{u}}

private theorem closed_from_empty {S T : Scheme.{u}} (g : S ⟶ T) [IsEmpty S] :
    AlgebraicGeometry.IsClosedImmersion g where
  isClosedEmbedding := ⟨g.isOpenEmbedding.isEmbedding, (Set.range_eq_empty g).symm ▸ isClosed_empty⟩
  stalkMap_surjective x := isEmptyElim x

/-- The affine quotient test for a closed immersion persists on every
ordinary chart of its realization, including charts with empty inverse image. -/
theorem realizeMap_isClosedImmersion (f : X ⟶ Y) (hf : PointedMonoidScheme.IsClosedImmersion f) :
    AlgebraicGeometry.IsClosedImmersion (realizeMap k f) := by
  let F := realizeMap k f
  let U := Scheme.IsLocallyDirected.openCover (chartDiagram k Y)
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @AlgebraicGeometry.IsClosedImmersion) U).mpr
  intro i
  change AlgebraicGeometry.IsClosedImmersion (pullback.snd F (chartι k i))
  obtain ⟨B,q,l,surj,sq⟩ := hf i.alg i.ι i.presentation.isOpen
  obtain ⟨ol,hr⟩ := openPullback_properties sq
  cases subsingleton_or_nontrivial B with
  | inl hb =>
    have : IsEmpty (pullback F (chartι k i) : Scheme.{u}) := ⟨fun z => by
      let x := (pullback.fst F (chartι k i)) z
      have hy : F x ∈ Set.range (chartι k i) := ⟨(pullback.snd F (chartι k i)) z,
        (congrArg (fun m : pullback F (chartι k i) ⟶ realize k Y => m z) (pullback.condition (f := F) (g := chartι k i))).symm⟩
      have hs := (chart_range_iff k i _).mp hy
      change support k (realizeMap k f x) ∈ i.val at hs
      rw [support_naturality] at hs
      have hx : support k x ∈ Set.range l.val.hom.base := hr.symm ▸ (i.mem_iff _).mp hs
      obtain ⟨a,_⟩ := hx
      exact (spectrum_isEmpty_of_subsingleton (A := B)).false a⟩
    exact closed_from_empty _
  | inr hB =>
    have := fromAffine_isOpenImmersion k l
    let q' := aff k (A := B) (B := i.alg) (affineMap q)
    have hc : AlgebraicGeometry.IsClosedImmersion q' := by
      change AlgebraicGeometry.IsClosedImmersion (aff k (affineMap q))
      rw [aff_affineMap]
      exact PointedMonoidAlgebra.specMap_isClosedImmersion k q surj
    have s : IsPullback (fromAffine k l) q' F (chartι k i) := by
      apply IsPullback.flip
      apply AlgebraicGeometry.IsOpenImmersion.isPullback
      · exact (fromAffine_comp k l f).trans <|
          (congrArg (fromAffine k) sq.w).trans <|
          (fromAffine_precomp k (affineMap q) i.ι).trans <|
          congrArg (q' ≫ ·) (fromAffine_chart k i)
      · ext x
        change realizeMap k f x ∈ Set.range (chartι k i) ↔ x ∈ Set.range (fromAffine k l)
        rw [chart_range_iff, fromAffine_range_iff, support_naturality, hr]
        exact i.mem_iff _
    rw [← s.isoPullback_inv_snd]
    infer_instance

end NagataVerification.Realization
