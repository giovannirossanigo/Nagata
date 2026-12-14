import NagataVerification.Definition2_1
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero

set_option linter.style.header false

/-! # Definition 2.11 — localization of pointed monoids -/

namespace NagataVerification.PointedLocalization

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The initiality of localization among pointed algebras inverting the denominators. -/
theorem existsUnique_lift (T : Submonoid A) (f : A →*₀ B) (h : ∀ t : T, IsUnit (f t)) :
    ∃! g : Localization T →*₀ B, ∀ a : A, g (Localization.monoidOf T a) = f a := by
  let l := Localization.monoidOf T
  refine ⟨l.lift₀ f h, l.lift_eq (g := f.toMonoidHom) h, fun g hg => ?_⟩
  apply DFunLike.ext
  intro x
  exact DFunLike.congr_fun (l.lift_unique (g := f.toMonoidHom) h (j := g.toMonoidHom) hg).symm x

/-- Equality of fractions allows an extra multiplier since zero divisors
and noncancellative denominators are allowed. -/
theorem fraction_eq_iff (T : Submonoid A) (a b : A) (t u : T) :
    Localization.mk a t = Localization.mk b u ↔
      ∃ v : T, (v : A) * ((u : A) * a) = (v : A) * ((t : A) * b) :=
  Localization.mk_eq_mk_iff.trans Localization.r_iff_exists

end NagataVerification.PointedLocalization
