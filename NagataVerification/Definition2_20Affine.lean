import NagataVerification.Definition2_20

set_option linter.style.header false

/-! # Definition 2.20 — affine inverse images of a closed immersion -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}}

private theorem range_restriction_chart (U : Opens Y.toSheafedSpace) (e : X ≅ Y.restrict U) :
    Set.range (e.hom ≫ Y.ofRestrict U).val.hom.base = U.carrier := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (e.hom.val.hom.base x).property
  · intro hy
    let z : U := ⟨y, hy⟩
    exact ⟨e.inv.val.hom.base z,
      congrArg (fun m : Y.restrict U ⟶ Y => m.val.hom.base z) (e.inv_hom_id_assoc (Y.ofRestrict U))⟩

/-- The scheme-theoretic quotient on each affine-open test identifies the
literal open inverse image with an affine scheme. -/
theorem IsClosedImmersion.isAffineMorphism {f : X ⟶ Y} (hf : IsClosedImmersion f) :
    IsAffineMorphism f := by
  rintro U ⟨A, ⟨e⟩⟩
  let j := e.hom ≫ Y.ofRestrict U
  have hj := isOpenImmersion_of_iso_restrict U e
  obtain ⟨B, k, l, _, sq⟩ := hf A j hj
  let : SheafedSpace.IsOpenImmersion j.val := hj
  obtain ⟨hl, hr⟩ := openPullback_properties sq
  obtain ⟨V, el, eq⟩ := IsOpenImmersion.exists_iso_restrict _ hl
  have rg := range_restriction_chart V el
  rw [eq, hr, range_restriction_chart U e] at rg
  have hV : V = (Opens.map f.val.hom.base).obj U := SetLike.coe_injective rg.symm
  exact hV ▸ ⟨B, ⟨el⟩⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

private theorem affineMap_comp_coords {C : Type u} [CommMonoidWithZero C]
    (g : A →*₀ B) (h : B →*₀ C) : affineMap (h.comp g) = affineMap h ≫ affineMap g :=
  Subtype.ext (affineSheafedSpaceMap_comp g h)

/-- For a map of affine monoid schemes, the scheme-theoretic closed immersion
condition is exactly surjectivity of the given coordinate homomorphism. -/
theorem affineMap_isClosedImmersion_iff (f : A →*₀ B) :
    IsClosedImmersion (affineMap f) ↔ Function.Surjective f := by
  refine ⟨?_, affineMap_isClosedImmersion f⟩
  intro closed
  obtain ⟨D, q, l, surj, sq⟩ := closed (.of A) (𝟙 _) (by
    change SheafedSpace.IsOpenImmersion (𝟙 _)
    infer_instance)
  have : IsIso l := sq.isIso_fst_of_isIso
  let k : B →*₀ D := coordinateMap l.val
  let r : D →*₀ B := coordinateMap (inv l).val
  have kl : affineMap k = l := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ l.property)
  have rl : affineMap r = inv l := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (inv l).property)
  have cancel : r.comp k = MonoidWithZeroHom.id B := by
    apply affineSheafedSpaceMap_injective
    change (affineMap (r.comp k)).val = _
    rw [affineMap_comp_coords, kl, rl, IsIso.inv_hom_id]
    exact affineSheafedSpaceMap_id.symm
  have ident : k.comp f = q := by
    apply affineSheafedSpaceMap_injective
    change (affineMap (k.comp f)).val = _
    rw [affineMap_comp_coords, kl, sq.w, Category.comp_id]
    rfl
  intro b
  obtain ⟨a, ha⟩ := surj (k b)
  exact ⟨a, ((DFunLike.congr_fun cancel (f a)).symm.trans
    ((congrArg r ((DFunLike.congr_fun ident a).trans ha)).trans (DFunLike.congr_fun cancel b)))⟩

end NagataVerification.PointedMonoidScheme
