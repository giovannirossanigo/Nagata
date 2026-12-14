import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.GroupWithZero.WithZero

set_option linter.style.header false

/-!
# Definition2_14

STATUS: COMPLETE for the cancellation model and pointed fraction-group construction.
-/


/-!
# Definition 2.14: the pointed fraction group

The non-zero-divisors of a nontrivial cancellative pointed commutative monoid
are exactly its nonzero elements. We take their Grothendieck group and adjoin zero,
exactly as in the manuscript. The canonical map is injective (Remark 2.15).
-/

namespace NagataVerification

/-- The paper's cancellation condition is exactly mathlib's cancellation-away-from-zero
typeclass. Nontriviality is required separately by the paper. -/
theorem cancellation_iff_isCancelMulZero
    {A : Type*} [CommMonoidWithZero A] :
    (∀ t : A, t ≠ 0 → ∀ a b : A, t * a = t * b → a = b) ↔
      IsCancelMulZero A := by
  rw [isCancelMulZero_iff_forall_isRegular]
  simp only [Commute.isRegular_iff (Commute.all _)]
  rfl

variable (A : Type*) [CommMonoidWithZero A]

/-- The group completion of the nonzero elements with an absorbing zero adjoined. -/
abbrev PointedFractionGroup := WithZero (Algebra.GrothendieckGroup (nonZeroDivisors A))

/-- The construction is nontrivial and every nonzero element is invertible. -/
theorem pointedFractionGroup_is_pointed_group :
    (0 : PointedFractionGroup A) ≠ 1 ∧
      ∀ x : PointedFractionGroup A, x ≠ 0 → IsUnit x :=
  ⟨zero_ne_one, fun _ hx => hx.isUnit⟩

variable [Nontrivial A] [IsCancelMulZero A]

/-- The canonical zero-preserving map to the pointed fraction group. -/
noncomputable def pointedFractionGroupMap : A →*₀ PointedFractionGroup A := by
  classical
  let f : A → PointedFractionGroup A := fun a =>
    if h : a = 0 then 0 else
      (Algebra.GrothendieckGroup.of ⟨a, mem_nonZeroDivisors_of_ne_zero h⟩ :
        Algebra.GrothendieckGroup (nonZeroDivisors A))
  refine { toFun := f, map_zero' := ?_, map_one' := ?_, map_mul' := ?_ }
  · simp [f]
  · dsimp only [f]
    rw [dite_eq_right one_ne_zero]
    change ((Algebra.GrothendieckGroup.of (1 : nonZeroDivisors A) :
      Algebra.GrothendieckGroup (nonZeroDivisors A)) : PointedFractionGroup A) = 1
    rw [map_one, WithZero.coe_one]
  · intro a b
    by_cases ha : a = 0
    · subst a; simp [f]
    by_cases hb : b = 0
    · subst b; simp [f]
    have hab := mul_ne_zero ha hb
    simp only [f, dite_eq_right ha, dite_eq_right hb, dite_eq_right hab]
    rw [← WithZero.coe_mul, ← map_mul]
    rfl

/-- Nonzero elements map to their class in the ordinary group completion. -/
theorem pointedFractionGroupMap_of_ne_zero (a : A) (ha : a ≠ 0) :
    pointedFractionGroupMap A a =
      (Algebra.GrothendieckGroup.of ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ :
        Algebra.GrothendieckGroup (nonZeroDivisors A)) := by
  classical
  simp [pointedFractionGroupMap, ha]

/-- Remark 2.15, second assertion: the pointed fraction-group map is injective. -/
theorem pointedFractionGroupMap_injective :
    Function.Injective (pointedFractionGroupMap A) := by
  let : IsCancelMul (nonZeroDivisors A) := { }
  intro a b hab
  by_cases ha : a = 0
  · subst a
    by_contra hb
    rw [map_zero, pointedFractionGroupMap_of_ne_zero A b (Ne.symm hb)] at hab
    exact WithZero.coe_ne_zero hab.symm
  by_cases hb : b = 0
  · subst b
    rw [map_zero, pointedFractionGroupMap_of_ne_zero A a ha] at hab
    exact False.elim (WithZero.coe_ne_zero hab)
  rw [pointedFractionGroupMap_of_ne_zero A a ha,
    pointedFractionGroupMap_of_ne_zero A b hb] at hab
  exact congrArg Subtype.val (Algebra.GrothendieckGroup.of_injective
    (WithZero.coe_injective hab))

end NagataVerification
