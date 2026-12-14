import Mathlib.Algebra.GroupWithZero.Prod
import NagataVerification.Definition2_1
import NagataVerification.Definition2_8
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

set_option linter.style.header false

/-!
# the construction of monoid pushouts — pushouts of pointed commutative monoids

The two embeddings in the product monoid become zero-preserving after
identifying the scalars. Every element of the resulting pushout is the
product of elements from the two factors.
-/

namespace NagataVerification

open CategoryTheory CategoryTheory.Limits

universe u
variable {R B C : Type u} [CommMonoidWithZero R] [CommMonoidWithZero B] [CommMonoidWithZero C]
    (f : R →*₀ B) (g : R →*₀ C)

/-- The relations identifying the two ways of mapping a scalar into the product. -/
def pointedPushoutCongruence : Con (B × C) :=
  conGen (fun x y => ∃ a : R, x = (f a, 1) ∧ y = (1, g a))

abbrev pointedPushout := (pointedPushoutCongruence f g).Quotient

private theorem pointedPushout_balance (a : R) :
    congruenceQuotientMap (pointedPushoutCongruence f g) (f a, 1) =
      congruenceQuotientMap (pointedPushoutCongruence f g) (1, g a) :=
  (congruenceQuotientMap_eq_iff _ _ _).mpr (ConGen.Rel.of _ _ ⟨a, rfl, rfl⟩)

private theorem pointedPushout_zero :
    congruenceQuotientMap (pointedPushoutCongruence f g) (0, 1) = 0 ∧
    congruenceQuotientMap (pointedPushoutCongruence f g) (1, 0) = 0 := by
  let q := congruenceQuotientMap (pointedPushoutCongruence f g)
  have h : q (0, 1) = q (1, 0) := by simpa only [map_zero] using pointedPushout_balance f g 0
  have h₀ : q ((0, 1) * (1, 0)) = 0 := by
    rw [show ((0, 1) * (1, 0) : B × C) = 0 by ext <;> simp, map_zero]
  have hx : q (0, 1) = 0 := calc
    q (0, 1) = q (0, 1) * q (0, 1) := by rw [← map_mul]; congr 1; ext <;> simp
    _ = q (0, 1) * q (1, 0) := congrArg (q (0, 1) * ·) h
    _ = 0 := (map_mul q _ _).symm.trans h₀
  exact ⟨hx, h.symm.trans hx⟩

/-- First structural map of the pushout. -/
def pointedPushoutInl : B →*₀ pointedPushout f g where
  toFun b := congruenceQuotientMap (pointedPushoutCongruence f g) (b, 1)
  map_zero' := (pointedPushout_zero f g).1
  map_one' := rfl
  map_mul' b c := by
    let q := congruenceQuotientMap (pointedPushoutCongruence f g)
    change q (b * c, 1) = q (b, 1) * q (c, 1)
    rw [← map_mul]; simp

/-- Second structural map of the pushout. -/
def pointedPushoutInr : C →*₀ pointedPushout f g where
  toFun c := congruenceQuotientMap (pointedPushoutCongruence f g) (1, c)
  map_zero' := (pointedPushout_zero f g).2
  map_one' := rfl
  map_mul' b c := by
    let q := congruenceQuotientMap (pointedPushoutCongruence f g)
    change q (1, b * c) = q (1, b) * q (1, c)
    rw [← map_mul]; simp

theorem pointedPushout_comm : (pointedPushoutInl f g).comp f = (pointedPushoutInr f g).comp g :=
  MonoidWithZeroHom.ext (pointedPushout_balance f g)

theorem pointedPushout_pure (b : B) (c : C) :
    pointedPushoutInl f g b * pointedPushoutInr f g c =
      congruenceQuotientMap (pointedPushoutCongruence f g) (b, c) := by
  let q := congruenceQuotientMap (pointedPushoutCongruence f g)
  change q (b, 1) * q (1, c) = _
  rw [← map_mul]
  simp [q]

theorem pointedPushout_exists_pair (x : pointedPushout f g) :
    ∃ b c, pointedPushoutInl f g b * pointedPushoutInr f g c = x := by
  obtain ⟨⟨b,c⟩, rfl⟩ := congruenceQuotientMap_surjective (pointedPushoutCongruence f g) x
  exact ⟨b, c, pointedPushout_pure f g b c⟩

/-- A surjection remains surjective after pushout: the contributions of the
first factor can all be written using coefficients of the second factor. -/
theorem pointedPushoutInr_surjective (hf : Function.Surjective f) :
    Function.Surjective (pointedPushoutInr f g) := by
  intro x
  obtain ⟨b, c, hx⟩ := pointedPushout_exists_pair f g x
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨g a * c, ?_⟩
  rw [map_mul]
  exact (congrArg (· * pointedPushoutInr f g c) (pointedPushout_balance f g a).symm).trans hx

section Universal
variable {E : Type u} [CommMonoidWithZero E] (p : B →*₀ E) (q : C →*₀ E)
    (w : p.comp f = q.comp g)

private def productMap : B × C →*₀ E where
  toFun x := p x.1 * q x.2
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

/-- The pointed homomorphism defined by two balanced homomorphisms on the factors. -/
def pointedPushoutDesc : pointedPushout f g →*₀ E :=
  congruenceQuotientLift _ (productMap p q) ((Con.conGen_le (c := Con.ker (productMap p q))).mpr (by
    rintro _ _ ⟨a, rfl, rfl⟩
    change p (f a) * q 1 = p 1 * q (g a)
    rw [map_one, map_one, mul_one, one_mul]
    exact DFunLike.congr_fun w a))

theorem pointedPushoutDesc_inl : (pointedPushoutDesc f g p q w).comp (pointedPushoutInl f g) = p :=
  MonoidWithZeroHom.ext (fun x => by change p x * q 1 = p x; rw [map_one, mul_one])

theorem pointedPushoutDesc_inr : (pointedPushoutDesc f g p q w).comp (pointedPushoutInr f g) = q :=
  MonoidWithZeroHom.ext (fun x => by change p 1 * q x = q x; rw [map_one, one_mul])

theorem pointedPushout_hom_ext (a b : pointedPushout f g →*₀ E)
    (h : a.comp (pointedPushoutInl f g) = b.comp (pointedPushoutInl f g))
    (k : a.comp (pointedPushoutInr f g) = b.comp (pointedPushoutInr f g)) : a = b := by
  apply MonoidWithZeroHom.ext
  intro x
  obtain ⟨s, t, rfl⟩ := pointedPushout_exists_pair f g x
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun h s) (DFunLike.congr_fun k t)

/-- The explicit balanced quotient is a categorical pushout in pointed commutative monoids. -/
theorem pointedPushout_isPushout :
    @IsPushout PointedCommMonCat _ (.of R) (.of B) (.of C) (.of (pointedPushout f g))
      f g (pointedPushoutInl f g) (pointedPushoutInr f g) := by
  apply IsPushout.of_isColimit' ⟨pointedPushout_comm f g⟩
  apply PushoutCocone.isColimitAux'
  intro s
  let l := pointedPushoutDesc f g s.inl s.inr s.condition
  exact ⟨l, pointedPushoutDesc_inl _ _ _ _ _, pointedPushoutDesc_inr _ _ _ _ _,
    fun {m} h k => pointedPushout_hom_ext _ _ m l (h.trans (pointedPushoutDesc_inl _ _ _ _ _).symm)
      (k.trans (pointedPushoutDesc_inr _ _ _ _ _).symm)⟩

end Universal
end NagataVerification
