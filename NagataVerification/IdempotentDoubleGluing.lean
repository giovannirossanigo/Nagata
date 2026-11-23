import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

set_option linter.style.header false

/-! # Doubling an ordinary clopen subscheme

This is the ordinary-scheme gluing which occurs upon realizing
the idempotent double. The two copies agree on one summand.
-/

namespace NagataVerification.OrdinaryClopenDouble

open CategoryTheory Limits AlgebraicGeometry
universe u
variable (A B : Scheme.{u})

/-- The two copies of a scheme with one chosen common summand. -/
noncomputable abbrev chart₁ : A ⨿ B ⟶ A ⨿ (B ⨿ B) :=
  coprod.map (𝟙 A) (coprod.inl : B ⟶ B ⨿ B)

noncomputable abbrev chart₂ : A ⨿ B ⟶ A ⨿ (B ⨿ B) :=
  coprod.map (𝟙 A) (coprod.inr : B ⟶ B ⨿ B)

/-- Gluing along the common summand leaves it unchanged and duplicates
the other summand. -/
theorem isPushout :
    IsPushout (coprod.inl : A ⟶ A ⨿ B) (coprod.inl : A ⟶ A ⨿ B)
      (chart₁ A B) (chart₂ A B) := by
  apply IsPushout.of_isColimit' ⟨by simp⟩
  apply PushoutCocone.isColimitAux'
  intro c
  let g := coprod.desc (coprod.inl ≫ c.inl)
    (coprod.desc (coprod.inr ≫ c.inl) (coprod.inr ≫ c.inr))
  have l : chart₁ A B ≫ g = c.inl := by
    apply coprod.hom_ext <;> simp [g]
  have r : chart₂ A B ≫ g = c.inr := by
    apply coprod.hom_ext
    · simpa only [chart₂, coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, g]
        using c.condition
    · simp [g]
  refine ⟨g,l,r,?_⟩
  intro m ml mr
  change chart₁ A B ≫ m = c.inl at ml
  change chart₂ A B ≫ m = c.inr at mr
  apply coprod.hom_ext
  · simpa [g] using congrArg ((coprod.inl : A ⟶ A ⨿ B) ≫ ·) ml
  · apply coprod.hom_ext
    · simpa [g] using congrArg ((coprod.inr : B ⟶ A ⨿ B) ≫ ·) ml
    · simpa [g] using congrArg ((coprod.inr : B ⟶ A ⨿ B) ≫ ·) mr

/-- The canonical fold on the resulting pushout. -/
noncomputable abbrev fold : A ⨿ (B ⨿ B) ⟶ A ⨿ B :=
  coprod.desc coprod.inl (coprod.desc coprod.inr coprod.inr)

theorem chart₁_fold : chart₁ A B ≫ fold A B = 𝟙 (A ⨿ B) := by
  apply coprod.hom_ext <;> simp

theorem chart₂_fold : chart₂ A B ≫ fold A B = 𝟙 (A ⨿ B) := by
  apply coprod.hom_ext <;> simp

private theorem closed_left : IsClosedImmersion (coprod.inl : A ⟶ A ⨿ B) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← (isCompl_range_inl_inr A B).symm.compl_eq]
  exact (IsOpenImmersion.isOpen_range (coprod.inr : B ⟶ A ⨿ B)).isClosed_compl

private theorem closed_right : IsClosedImmersion (coprod.inr : B ⟶ A ⨿ B) := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [← (isCompl_range_inl_inr A B).compl_eq]
  exact (IsOpenImmersion.isOpen_range (coprod.inl : A ⟶ A ⨿ B)).isClosed_compl

/-- The fold of the two copies of any clopen complement is finite. -/
theorem fold_finite : IsFinite (fold A B) := by
  have := closed_left A B
  have := closed_right A B
  dsimp only [fold]
  infer_instance

end NagataVerification.OrdinaryClopenDouble
