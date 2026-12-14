import NagataVerification.Definition4_2

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u

/-- The zero ideal on a nonempty affine scheme has a one-chart presentation
with no generators. Its blowup therefore has no affine charts and is empty. -/
noncomputable def emptyCenterBlowupCover (A : Type u) [CommMonoidWithZero A] :
    AffineBlowupCover (IdealSheaf.affineGenerated (∅ : Set A)) where
  index := PUnit
  coord _ := .of A
  incl _ := 𝟙 _
  isOpen _ := inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine A).toSheafedSpace))
  covers x := ⟨PUnit.unit,x,rfl⟩
  generators _ := ∅
  presents _ := IdealSheaf.extend_id _

theorem emptyCenterBlowupCover_empty (A : Type u) [CommMonoidWithZero A] :
    IsEmpty (emptyCenterBlowupCover A).blowup.toSheafedSpace := by
  constructor
  intro x
  obtain ⟨i,y,_⟩ := (emptyCenterBlowupCover A).inclusion_covers x
  obtain ⟨j,_,_⟩ := affineBaseBlowupChart_cover (∅ : Set A) y
  exact j.property

/-- A modification preserving the empty open need not be surjective. -/
theorem modification_not_surjective (A : Type u) [CommMonoidWithZero A] [Nontrivial A] :
    IsModificationPreserving (⊥ : Opens (affine A).toSheafedSpace)
      (emptyCenterBlowupCover A).blowupMap ∧
    ¬ Function.Surjective (emptyCenterBlowupCover A).blowupMap.val.hom.base := by
  constructor
  · have h := IsModificationPreserving.blowup
      (IsModificationPreserving.id (W := (⊥ : Opens (affine A).toSheafedSpace)))
      (emptyCenterBlowupCover A) (fun _ => Set.finite_empty) (by intro x hx; exact hx.elim)
    simpa only [Category.comp_id] using h
  · intro h
    obtain ⟨x,_⟩ := h maximalPoint
    exact (emptyCenterBlowupCover_empty A).false x

end NagataVerification.PointedMonoidScheme
