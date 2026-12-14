import NagataVerification.PointedMonoidSchemes

set_option linter.style.header false

/-! # Lemma 2.22

Every point of a nonempty affine spectrum specializes to its unique closed
point. The final assertion identifies all open neighborhoods of that point.
-/

namespace NagataVerification.PointedMonoidSpectrum

variable {A : Type*} [CommMonoidWithZero A] [Nontrivial A]

theorem specializes_maximalPoint (p : PointedMonoidSpectrum A) : p ⤳ maximalPoint := by
  apply specializes_iff_forall_open.mpr
  intro U hU hm
  rw [open_eq_univ_of_mem_maximalPoint U hU hm]
  trivial

theorem isClosed_singleton_maximalPoint : IsClosed ({maximalPoint} : Set (PointedMonoidSpectrum A)) := by
  have eq : ({maximalPoint} : Set (PointedMonoidSpectrum A)) = vanishing maximalPoint.asIdeal := by
    ext p
    constructor
    · rintro rfl
      exact fun _ ha => ha
    · intro h
      exact PointedMonoidSpectrum.ext (le_antisymm (ideal_le_maximalPoint p) h)
  rw [eq]
  exact isClosed_vanishing _

theorem isClosed_singleton_iff (p : PointedMonoidSpectrum A) :
    IsClosed ({p} : Set (PointedMonoidSpectrum A)) ↔ p = maximalPoint := by
  constructor
  · intro hp
    exact ((specializes_maximalPoint p).mem_closed hp (Set.mem_singleton p)).symm
  · rintro rfl
    exact isClosed_singleton_maximalPoint

end NagataVerification.PointedMonoidSpectrum
