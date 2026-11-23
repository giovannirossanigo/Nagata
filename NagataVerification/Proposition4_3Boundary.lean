import NagataVerification.Proposition4_3
import NagataVerification.Lemma4_6Boundary

set_option linter.style.header false

/-! # Refining an existing compactification and the affine-source theorem -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y Z S : PointedMonoidScheme.{u}}

private theorem range_after_iso (e : X ≅ Y) (j : Y ⟶ Z) :
    Set.range (e.hom ≫ j).val.hom.base = Set.range j.val.hom.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨e.inv.val.hom.base y, congrArg (fun m : Y ⟶ Z => m.val.hom.base y) (e.inv_hom_id_assoc j)⟩

/-- Any given compactification over a quasi-compact quasi-separated base can be refined over the same base to have cancellable
boundary. Its open immersion has the original source and composite. -/
theorem compactification_with_cancellable_boundary_of_compactification
    (f : X ⟶ S) (i : X ⟶ Y) (g : Y ⟶ S) (fac : i ≫ g = f)
    [hi : SheafedSpace.IsOpenImmersion i.val] (hg : IsProper g) (hf : IsQuasiCompact f)
    (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (q : Z ⟶ S)
      (hj : SheafedSpace.IsOpenImmersion j.val), j ≫ q = f ∧ IsProper q ∧ IsQuasiCompact j ∧
      HasCancellableBoundary Z ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩ := by
  obtain ⟨W,e,eq⟩ := IsOpenImmersion.exists_iso_restrict i hi
  have range : Set.range i.val.hom.base = W.carrier := by
    rw [← eq,range_after_iso]
    exact Subtype.range_coe
  have hc : IsCompact W.carrier := by
    rw [← range, ← Set.image_univ]
    exact (hf.source c).image i.val.hom.base.hom.continuous
  obtain ⟨Z,p,j,hp,sq,hj,cj,bound⟩ := exists_proper_modification_with_cancellable_boundary
    (hg.2.1.2.source c) (hg.1.isQuasiSeparated.source qs) W hc
  have : IsIso e.hom.val := (forgetToSheafedSpace.mapIso e).isIso_hom
  have hopen : SheafedSpace.IsOpenImmersion (e.hom ≫ j).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (e.hom.val ≫ j.val))
  refine ⟨Z,e.hom ≫ j,p ≫ g,hopen,?_,hp.comp hg,
    (isClosedImmersion_of_isIso e.hom).isQuasiCompact.comp cj,?_⟩
  · rw [Category.assoc, ← Category.assoc j, sq.w, Category.id_comp, ← Category.assoc, eq,fac]
  · have heq : (⟨Set.range (e.hom ≫ j).val.hom.base, hopen.base_open.isOpen_range⟩ :
        Opens Z.toSheafedSpace) = (Opens.map p.val.hom.base).obj W := by
      apply SetLike.coe_injective
      change Set.range (e.hom ≫ j).val.hom.base = p.val.hom.base ⁻¹' W.carrier
      rw [range_after_iso,(openPullback_properties sq).2]
      change p.val.hom.base ⁻¹' Set.range (Subtype.val : W → Y.toSheafedSpace) = _
      rw [Subtype.range_coe]
      rfl
    exact heq.symm ▸ bound

/-- The affine-source case of Theorem 4.17, including the local boundary
condition, over the prescribed quasi-compact quasi-separated base. -/
theorem affine_compactification_with_cancellable_boundary (f : X ⟶ S) (aff : IsAffine X)
    (hf : LocallyOfFiniteType f) (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (p : Z ⟶ S)
      (hj : SheafedSpace.IsOpenImmersion j.val), j ≫ p = f ∧ IsProper p ∧ IsQuasiCompact j ∧
      HasCancellableBoundary Z ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩ := by
  obtain ⟨Z,j,p,dense,qj,hp,fac⟩ := affine_compactification f aff hf qs
  have : SheafedSpace.IsOpenImmersion j.val := dense.1
  exact compactification_with_cancellable_boundary_of_compactification f j p fac hp
    (fac ▸ qj.comp hp.2.1.2) c qs

end NagataVerification.PointedMonoidScheme
