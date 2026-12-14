import NagataVerification.Definition2_27Geometry
import NagataVerification.Lemma4_7
import NagataVerification.Lemma4_12
import NagataVerification.Proposition3_10
import NagataVerification.Definition4_2
import NagataVerification.Remark2_32

set_option linter.style.header false

/-! # Making a quasi-compact open the complement of a cancellable boundary -/

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

private theorem unitLocus_image_iff {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (S : Set A) (k : A →*₀ B) (q : PointedMonoidSpectrum B) :
    q ∈ (affineGenerated (k '' S)).unitLocus ↔ comap k q ∈ (affineGenerated S).unitLocus := by
  classical
  have H : k '' S ⊆ q.asIdeal ↔ S ⊆ (comap k q).asIdeal :=
    ⟨fun h a ha => h ⟨a, ha, rfl⟩, fun h _ ⟨a, ha, eq⟩ => eq ▸ h ha⟩
  have h1 : q ∉ (affineGenerated (k '' S)).unitLocus ↔ k '' S ⊆ q.asIdeal :=
    mem_vanishingLocus_affineGenerated _ _
  have h2 : comap k q ∉ (affineGenerated S).unitLocus ↔ S ⊆ (comap k q).asIdeal :=
    mem_vanishingLocus_affineGenerated _ _
  exact not_iff_not.mp (h1.trans (H.trans h2.symm))

/-- The unit locus of a quasi-coherent ideal commutes with arbitrary base change. -/
theorem unitLocus_extend (I : IdealSheaf Y) (hI : I.IsQuasiCoherent) (f : X ⟶ Y) :
    (I.extend f).unitLocus = (Opens.map f.val.hom.base).obj I.unitLocus := by
  apply SetLike.ext
  intro x
  refine ⟨?_, mem_unitLocus_extend I f x⟩
  intro h
  obtain ⟨A, i, hi, y, hy⟩ := exists_affineChart Y (f.val.hom.base x)
  obtain ⟨B,j,hj,⟨q,hq⟩,hr⟩ := exists_affine_in_open X
    (f.val.hom.base ⁻¹' Set.range i.val.hom.base)
    (hi.base_open.isOpen_range.preimage f.val.hom.base.hom.continuous) x ⟨y,hy⟩
  obtain ⟨r, fac⟩ := factor_through_open i (j ≫ f)
    (by rintro _ ⟨z,rfl⟩; exact hr ⟨z,rfl⟩)
  let k := coordinateMap r.val
  have hk : affineMap k = r := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ r.property)
  obtain ⟨S, he⟩ := hI A i hi
  have hm := mem_unitLocus_extend (I.extend f) j q (hq ▸ h)
  rw [← extend_comp, ← fac, extend_comp, he, ← hk, affineGenerated_extend] at hm
  have h' := (unitLocus_image_iff S k q).mp hm
  rw [← he] at h'
  have H := (mem_unitLocus_extend_open_iff I i (comap k q)).mp h'
  have eq : i.val.hom.base (comap k q) = f.val.hom.base x := by
    exact (congrArg (fun m : affine B ⟶ Y => m.val.hom.base q)
      ((congrArg (· ≫ i) hk).trans fac)).trans (congrArg f.val.hom.base hq)
  change f.val.hom.base x ∈ I.unitLocus
  exact eq ▸ H

/-- The unit locus of an invertible ideal has a cancellable local boundary. -/
theorem IsInvertible.hasCancellableBoundary {I : IdealSheaf X} (h : I.IsInvertible) :
    HasCancellableBoundary X I.unitLocus := by
  intro x
  obtain ⟨A, j, hj, hx, free⟩ := h x
  obtain ⟨t, ht, eq⟩ := (free_iff_exists_principal _).mp free
  refine ⟨A, j, t, hj, hx, fun _ _ H => ht H, ?_⟩
  ext q
  change j.val.hom.base q ∈ I.unitLocus ↔ t ∉ q.asIdeal
  rw [← mem_unitLocus_extend_open_iff I j q, eq]
  have hv : q ∉ (affineGenerated {t}).unitLocus ↔ ({t} : Set A) ⊆ (q.asIdeal : Set A) :=
    mem_vanishingLocus_affineGenerated _ _
  constructor
  · intro h ht
    exact (hv.mpr (Set.singleton_subset_iff.mpr ht)) h
  · intro h
    by_contra hn
    exact h ((hv.mp hn) (Set.mem_singleton _))

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
variable {Y X : PointedMonoidScheme.{u}}

/-- The final modification of Theorem 4.18. The original open is preserved
and its immersion in the modification is quasi-compact with cancellable
boundary. The modification is proper over the original scheme. -/
theorem exists_modification_with_cancellable_boundary (compact : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (W : Opens Y.toSheafedSpace) (cw : IsCompact W.carrier) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (j : Y.restrict W ⟶ Z),
      IsModificationPreserving W p ∧ IsProper p ∧ IsPullback j (𝟙 _) p (Y.ofRestrict W) ∧
      SheafedSpace.IsOpenImmersion j.val ∧ IsQuasiCompact j ∧
      HasCancellableBoundary Z ((Opens.map p.val.hom.base).obj W) := by
  obtain ⟨I, hI, hf, rfl⟩ := IdealSheaf.exists_finite_ideal_with_unitLocus compact qs W cw
  obtain ⟨D, fin, hinv, _⟩ := exists_blowup_of_finite_affine_presentations I hf
  obtain ⟨j, sq⟩ := D.isPullback_unitLocus
  have modif : IsModificationPreserving I.unitLocus D.blowupMap := by
    simpa only [Category.comp_id] using
      (IsModificationPreserving.id (W := I.unitLocus)).blowup D fin (show I.unitLocus ≤ I.unitLocus from le_rfl)
  have cw' : IsCompact (Set.range (Y.ofRestrict I.unitLocus).val.hom.base) := by
    change IsCompact (Set.range (Subtype.val : I.unitLocus → Y.toSheafedSpace))
    rwa [Subtype.range_coe]
  have hj := (openPullback_properties sq).1
  refine ⟨D.blowup, D.blowupMap, j, modif, D.isProper fin, sq, hj, ?_, ?_⟩
  · exact (qs.isQuasiCompact_open _ cw').baseChange sq.flip
  · rw [← I.unitLocus_extend hI D.blowupMap]
    exact hinv.hasCancellableBoundary

/-- Properness, the open pullback square, and the cancellable local boundary. -/
theorem exists_proper_modification_with_cancellable_boundary (compact : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (W : Opens Y.toSheafedSpace) (cw : IsCompact W.carrier) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (j : Y.restrict W ⟶ Z),
      IsProper p ∧ IsPullback j (𝟙 _) p (Y.ofRestrict W) ∧
      SheafedSpace.IsOpenImmersion j.val ∧ IsQuasiCompact j ∧
      HasCancellableBoundary Z ((Opens.map p.val.hom.base).obj W) := by
  obtain ⟨Z,p,j,_,rest⟩ := exists_modification_with_cancellable_boundary compact qs W cw
  exact ⟨Z,p,j,rest⟩

end NagataVerification.PointedMonoidScheme
