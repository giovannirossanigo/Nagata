import NagataVerification.Construction2_39
import NagataVerification.Lemma4_4

set_option linter.style.header false

/-! # Construction 2.39 — affine Rees projective charts of the global blowup -/

namespace NagataVerification.ReesMonoid

open CategoryTheory AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
universe u
variable {A : Type u} [CommMonoidWithZero A] (S : Set A) (u : S)

private noncomputable abbrev ordinary :=
  blowupChart (Localization.Away.monoidOf (u : A)) ⟨(u : A), Submonoid.mem_powers _⟩ S

/-- The spectrum of the degree-zero localization identifies canonically with
the chart used in the gluing construction. -/
noncomputable def chartIso : affine (degreeZero S u) ≅ affine (ordinary S u) where
  hom := affineMap (degreeZeroEquiv S u).symm.toMonoidWithZeroHom
  inv := affineMap (degreeZeroEquiv S u).toMonoidWithZeroHom
  hom_inv_id := by
    apply Subtype.ext
    change affineSheafedSpaceMap _ ≫ affineSheafedSpaceMap _ = 𝟙 _
    rw [← affineSheafedSpaceMap_comp]
    exact (congrArg affineSheafedSpaceMap
      (MonoidWithZeroHom.ext fun x => (degreeZeroEquiv S u).symm_apply_apply x)).trans
      affineSheafedSpaceMap_id
  inv_hom_id := by
    apply Subtype.ext
    change affineSheafedSpaceMap _ ≫ affineSheafedSpaceMap _ = 𝟙 _
    rw [← affineSheafedSpaceMap_comp]
    exact (congrArg affineSheafedSpaceMap
      (MonoidWithZeroHom.ext fun x => (degreeZeroEquiv S u).apply_symm_apply x)).trans
      affineSheafedSpaceMap_id

variable {Y : PointedMonoidScheme.{u}} {I : IdealSheaf Y}

/-- The standard projective chart at a degree-one generator, viewed on the global blowup. -/
noncomputable def chartInclusion (D : AffineBlowupCover I) (i : D.index) (a : D.generators i) :
    affine (degreeZero (D.generators i) a) ⟶ D.blowup :=
  (chartIso (D.generators i) a).hom ≫ affineBaseBlowupChart _ a ≫ D.inclusion i

instance chartInclusion_isOpen (D : AffineBlowupCover I) (i : D.index) (a : D.generators i) :
    SheafedSpace.IsOpenImmersion (chartInclusion D i a).val := by
  have : IsIso (chartIso (D.generators i) a).hom.val :=
    (forgetToSheafedSpace.mapIso (chartIso (D.generators i) a)).isIso_hom
  change SheafedSpace.IsOpenImmersion
    ((chartIso _ _).hom.val ≫ (affineBaseBlowupChart _ _).val ≫ (D.inclusion i).val)
  infer_instance

/-- These affine spectra of degree-zero homogeneous localizations cover the blowup. -/
theorem chartInclusion_cover (D : AffineBlowupCover I) (x : D.blowup.toSheafedSpace) :
    ∃ (i : D.index) (a : D.generators i),
      x ∈ Set.range (chartInclusion D i a).val.hom.base := by
  obtain ⟨i, y, rfl⟩ := D.inclusion_covers x
  obtain ⟨a, z, rfl⟩ := affineBaseBlowupChart_cover (D.generators i) y
  refine ⟨i, a, (chartIso (D.generators i) a).inv.val.hom.base z, ?_⟩
  change (D.inclusion i).val.hom.base ((affineBaseBlowupChart _ a).val.hom.base
    ((chartIso _ a).hom.val.hom.base ((chartIso _ a).inv.val.hom.base z))) = _
  have h := congrArg (fun f => (f : affine (ordinary _ a) ⟶ _).val.hom.base z)
    (chartIso (D.generators i) a).inv_hom_id
  exact congrArg (fun t => (D.inclusion i).val.hom.base ((affineBaseBlowupChart _ a).val.hom.base t)) h

end NagataVerification.ReesMonoid
