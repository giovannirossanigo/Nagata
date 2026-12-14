import Mathlib.GroupTheory.MonoidLocalization.Away
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero
import NagataVerification.Definition2_14

set_option linter.style.header false

/-!
# Remark2_15

STATUS: COMPLETE. Both injectivity assertions verified; the fraction-group proof is imported
from Definition2_14.
-/

-- This manuscript companion does not adopt mathlib's copyright/license header.

/-!
# Cancellation and localization of pointed commutative monoids

This formalizes the first assertion of Remark 2.15 immediately following
`def:cancellation` in `nagata.tex`. Its second assertion is proved in the imported
`Definition2_14` module as `pointedFractionGroupMap_injective`.
`CommMonoidWithZero` allows the zero monoid: no `Nontrivial` assumption is imposed.
Cancellation is stated for all elements, including zero.
-/

namespace NagataVerification

/-- A localization at the powers of `t` is injective exactly when multiplication
by `t` is injective. This applies to any model of the localization. -/
theorem localizationMap_injective_iff_cancellable
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (t : A) (f : Submonoid.LocalizationMap.AwayMap t B) :
    Function.Injective f ↔ ∀ a b : A, t * a = t * b → a = b := by
  rw [Submonoid.LocalizationMap.injective_iff]
  constructor
  · intro h a b hab
    exact (h (Submonoid.mem_powers t)).left hab
  · intro h x hx
    obtain ⟨n, rfl⟩ := hx
    have ht : IsRegular t := (Commute.isRegular_iff (Commute.all t)).2 h
    exact ht.pow n

/-- The paper's criterion: `t` is cancellable if and only if the canonical
map `A → A[t⁻¹]` is injective. -/
theorem cancellable_iff_localizationAway_injective
    {A : Type*} [CommMonoidWithZero A] (t : A) :
    (∀ a b : A, t * a = t * b → a = b) ↔
      Function.Injective (Localization.Away.monoidOf t) :=
  (localizationMap_injective_iff_cancellable t (Localization.Away.monoidOf t)).symm

end NagataVerification
