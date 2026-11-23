import NagataVerification.Definition2_2
import NagataVerification.Lemma4_7

set_option linter.style.header false

namespace NagataVerification

open PolynomialPointedMonoid
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

private theorem range_ulift {n : ℕ} (v : Fin n → B) :
    Set.range (fun i : ULift.{u} (Fin n) => v i.down) = Set.range v := by
  ext x
  exact ⟨fun ⟨i,hi⟩ => ⟨i.down,hi⟩,fun ⟨i,hi⟩ => ⟨⟨i⟩,hi⟩⟩

/-- Definition 2.3. Relative finite generation is equivalent to the existence
of a surjective morphism of coefficient algebras from a finite polynomial monoid. -/
theorem monoidFiniteType_iff_polynomial_quotient (f : A →*₀ B) :
    MonoidFiniteType f ↔ ∃ (n : ℕ) (p : PolynomialPointedMonoid A (ULift.{u} (Fin n)) →*₀ B),
      p.comp (coefficient A _) = f ∧ Function.Surjective p := by
  constructor
  · rintro ⟨n,v,gen⟩
    let w := fun i : ULift.{u} (Fin n) => v i.down
    refine ⟨n,PolynomialPointedMonoid.eval f w,MonoidWithZeroHom.ext (eval_coefficient f w),?_⟩
    apply (MonoidHom.mrange_eq_top (f := (PolynomialPointedMonoid.eval f w).toMonoidHom)).mp
    rw [range_eval,range_ulift v,gen]
  · rintro ⟨n,p,hp,surj⟩
    let v := fun i : Fin n => p (var A (ULift.up.{u} i))
    let w := fun i : ULift.{u} (Fin n) => v i.down
    have e : PolynomialPointedMonoid.eval f w = p := by
      apply PolynomialPointedMonoid.hom_ext
      · exact (MonoidWithZeroHom.ext (eval_coefficient f w)).trans hp.symm
      · exact eval_var f w
    refine ⟨n,v,?_⟩
    rw [← range_ulift v,← range_eval f w,e]
    exact (MonoidHom.mrange_eq_top (f := p.toMonoidHom)).mpr surj

end NagataVerification
