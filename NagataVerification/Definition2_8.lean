import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Group.Ideal

set_option linter.style.header false

/-!
# Definition2_8

STATUS: COMPLETE for the pointed quotient constructions and universal properties described
here.
-/


/-!
# Pointed congruence quotients

Constructions from `def:congruences` in `nagata.tex`, including the universal
property, null ideals, ideal quotients, and the quotient by a kernel congruence.
The zero monoid is allowed throughout.
-/

namespace NagataVerification

/-- The absorbing element of a congruence quotient is the class of zero. -/
instance congruenceQuotientCommMonoidWithZero
    {A : Type*} [CommMonoidWithZero A] (c : Con A) : CommMonoidWithZero c.Quotient where
  __ := (inferInstance : CommMonoid c.Quotient)
  zero := c.mk' 0
  zero_mul x := by
    obtain ⟨a, rfl⟩ := c.mk'_surjective x
    change c.mk' 0 * c.mk' a = c.mk' 0
    rw [← map_mul, zero_mul]
  mul_zero x := by
    obtain ⟨a, rfl⟩ := c.mk'_surjective x
    change c.mk' a * c.mk' 0 = c.mk' 0
    rw [← map_mul, mul_zero]

/-- The quotient map preserves both zero and one. -/
def congruenceQuotientMap {A : Type*} [CommMonoidWithZero A] (c : Con A) :
    A →*₀ c.Quotient := { c.mk' with map_zero' := rfl }

theorem congruenceQuotientMap_surjective
    {A : Type*} [CommMonoidWithZero A] (c : Con A) :
    Function.Surjective (congruenceQuotientMap c) := c.mk'_surjective

theorem congruenceQuotientMap_eq_iff
    {A : Type*} [CommMonoidWithZero A] (c : Con A) (a b : A) :
    congruenceQuotientMap c a = congruenceQuotientMap c b ↔ c a b := c.eq

/-- Construct the induced zero-preserving map on a congruence quotient. -/
def congruenceQuotientLift
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (c : Con A) (f : A →*₀ B) (hf : ∀ a b, c a b → f a = f b) :
    c.Quotient →*₀ B :=
  { c.lift f.toMonoidHom hf with map_zero' := map_zero f }

/-- The universal property in `CMon₀`: every compatible structural map
factors uniquely through the quotient by a zero-preserving homomorphism. -/
theorem congruenceQuotient_universal
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (c : Con A) (f : A →*₀ B) (hf : ∀ a b, c a b → f a = f b) :
    ∃! g : c.Quotient →*₀ B, g.comp (congruenceQuotientMap c) = f := by
  refine ⟨congruenceQuotientLift c f hf, ?_, ?_⟩
  · ext a
    rfl
  · intro g hg
    ext x
    obtain ⟨a, rfl⟩ := congruenceQuotientMap_surjective c x
    exact DFunLike.congr_fun hg a

/-- The equivalence class of zero is an ideal. -/
def congruenceNullIdeal {A : Type*} [CommMonoidWithZero A] (c : Con A) :
    SemigroupIdeal A where
  carrier := {a | c a 0}
  smul_mem' a b hb := by
    change c (a * b) 0
    simpa only [mul_zero] using c.mul (c.refl a) hb

theorem zero_mem_congruenceNullIdeal
    {A : Type*} [CommMonoidWithZero A] (c : Con A) :
    (0 : A) ∈ congruenceNullIdeal c := c.refl 0

/-- The ideal congruence collapses the ideal and leaves all other elements distinct. -/
def idealCongruence {A : Type*} [CommMonoidWithZero A] (I : SemigroupIdeal A) : Con A where
  r a b := a = b ∨ a ∈ I ∧ b ∈ I
  iseqv := {
    refl := fun a => Or.inl rfl
    symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    trans := by
      intro a b c hab hbc
      rcases hab with rfl | ⟨ha, hb⟩
      · exact hbc
      · rcases hbc with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩ }
  mul' := by
    intro a b c d hab hcd
    rcases hab with rfl | ⟨ha, hb⟩
    · rcases hcd with rfl | ⟨hc, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨I.mul_mem a hc, I.mul_mem a hd⟩
    · exact Or.inr ⟨by simpa only [mul_comm] using I.mul_mem c ha,
        by simpa only [mul_comm] using I.mul_mem d hb⟩

theorem idealQuotient_eq_iff
    {A : Type*} [CommMonoidWithZero A] (I : SemigroupIdeal A) (a b : A) :
    congruenceQuotientMap (idealCongruence I) a =
      congruenceQuotientMap (idealCongruence I) b ↔ a = b ∨ a ∈ I ∧ b ∈ I :=
  (idealCongruence I).eq

/-- The zero-membership hypothesis is explicit because mathlib's semigroup
ideals also allow the empty ideal, unlike the convention in the paper. -/
theorem idealCongruence_nullIdeal
    {A : Type*} [CommMonoidWithZero A] (I : SemigroupIdeal A) (h0 : (0 : A) ∈ I) :
    congruenceNullIdeal (idealCongruence I) = I := by
  ext a
  change (a = 0 ∨ a ∈ I ∧ 0 ∈ I) ↔ a ∈ I
  exact ⟨fun h => h.elim (fun h => h ▸ h0) And.left, fun h => Or.inr ⟨h, h0⟩⟩

theorem idealQuotient_eq_zero_iff
    {A : Type*} [CommMonoidWithZero A] (I : SemigroupIdeal A)
    (h0 : (0 : A) ∈ I) (a : A) :
    congruenceQuotientMap (idealCongruence I) a = 0 ↔ a ∈ I := by
  change congruenceQuotientMap (idealCongruence I) a =
    congruenceQuotientMap (idealCongruence I) 0 ↔ a ∈ I
  rw [congruenceQuotientMap_eq_iff]
  change a ∈ congruenceNullIdeal (idealCongruence I) ↔ a ∈ I
  rw [idealCongruence_nullIdeal I h0]

/-- The pointed quotient `A/I` is universal for maps killing `I`. -/
theorem idealQuotient_universal
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (I : SemigroupIdeal A) (f : A →*₀ B) (hf : ∀ a ∈ I, f a = 0) :
    ∃! g : (idealCongruence I).Quotient →*₀ B,
      g.comp (congruenceQuotientMap (idealCongruence I)) = f := by
  apply congruenceQuotient_universal
  intro a b hab
  rcases hab with rfl | ⟨ha, hb⟩
  · rfl
  · exact (hf a ha).trans (hf b hb).symm

/-- Every surjection is the quotient by its kernel congruence. -/
noncomputable def surjectiveQuotientEquiv
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) (hf : Function.Surjective f) : (Con.ker f).Quotient ≃* B :=
  Con.quotientKerEquivOfSurjective f.toMonoidHom hf

theorem surjectiveQuotientEquiv_commutes
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) (hf : Function.Surjective f) (a : A) :
    surjectiveQuotientEquiv f hf (congruenceQuotientMap (Con.ker f) a) = f a := rfl

theorem surjectiveQuotientEquiv_zero
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) (hf : Function.Surjective f) :
    surjectiveQuotientEquiv f hf 0 = 0 := map_zero f

/-- The algebraic image is embedded in the target via its kernel quotient. -/
def kernelQuotientEmbedding
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) : (Con.ker f).Quotient →*₀ B :=
  congruenceQuotientLift (Con.ker f) f (fun _ _ h => h)

theorem kernelQuotientEmbedding_injective
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) : Function.Injective (kernelQuotientEmbedding f) :=
  Con.kerLift_injective f.toMonoidHom

theorem kernelQuotientEmbedding_comp
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) :
    (kernelQuotientEmbedding f).comp (congruenceQuotientMap (Con.ker f)) = f := by
  ext a
  rfl

theorem kernelQuotientEmbedding_range
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) : Set.range (kernelQuotientEmbedding f) = Set.range f := by
  ext b
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := congruenceQuotientMap_surjective (Con.ker f) x
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨congruenceQuotientMap (Con.ker f) a, rfl⟩

/-- The kernel congruence is precisely the largest congruence through which
the map factors. This is the affine algebra behind `constr:schematic-image`. -/
theorem factorsThroughQuotient_iff
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (c : Con A) (f : A →*₀ B) :
    (∃ g : c.Quotient →*₀ B, g.comp (congruenceQuotientMap c) = f) ↔ c ≤ Con.ker f := by
  constructor
  · rintro ⟨g, hg⟩ a b hab
    change f a = f b
    rw [← hg]
    exact congrArg g ((congruenceQuotientMap_eq_iff c a b).mpr hab)
  · intro hc
    exact (congruenceQuotient_universal c f (fun _ _ h => hc h)).exists

/-- Every quotient factorization maps uniquely to the kernel quotient.
Contravariantly, this expresses the minimality of the affine closed image. -/
theorem kernelQuotient_universal
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (f : A →*₀ B) (c : Con A)
    (hc : ∃ g : c.Quotient →*₀ B, g.comp (congruenceQuotientMap c) = f) :
    ∃! q : c.Quotient →*₀ (Con.ker f).Quotient,
      q.comp (congruenceQuotientMap c) = congruenceQuotientMap (Con.ker f) := by
  apply congruenceQuotient_universal
  intro a b hab
  apply (congruenceQuotientMap_eq_iff (Con.ker f) a b).mpr
  exact (factorsThroughQuotient_iff c f).mp hc hab

end NagataVerification
