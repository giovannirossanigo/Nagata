import NagataVerification.Definition2_20Affine
import NagataVerification.Construction3_2
import Mathlib.Tactic.FinCases

set_option linter.style.header false

/-! # Warning 3.6

The three-element monoid with a square-zero element has one prime congruence.
Its spectrum maps to Spec(F₁), inducing a homeomorphism on congruence spaces,
although the coordinate homomorphism is not surjective.
-/

namespace NagataVerification.SquareZeroExample

open PointedMonoidScheme PointedMonoidSpectrum CategoryTheory

def Monoid := Fin 3

instance (n : ℕ) : OfNat Monoid n := inferInstanceAs (OfNat (Fin 3) n)

instance : Fintype Monoid := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq Monoid := inferInstanceAs (DecidableEq (Fin 3))

private def multiply (a b : Monoid) : Monoid :=
  if a = 0 ∨ b = 0 then 0 else if a = 1 then b else if b = 1 then a else 0

instance : CommMonoidWithZero Monoid where
  zero := 0
  one := 1
  mul := multiply
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide

instance : Nontrivial Monoid := ⟨0, 1, by decide⟩

abbrev epsilon : Monoid := 2

theorem epsilon_squared : epsilon * epsilon = 0 := rfl

def inclusion : PointedCommMonCat.fieldOne.{0} →*₀ Monoid where
  toFun x := if x = 0 then 0 else 1
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;> rfl

def reduction : Monoid →*₀ PointedCommMonCat.fieldOne.{0} where
  toFun x := if x = 1 then 1 else 0
  map_zero' := rfl
  map_one' := rfl
  map_mul' := by decide

theorem inclusion_not_surjective : ¬ Function.Surjective inclusion := by
  intro h
  obtain ⟨x, hx⟩ := h epsilon
  cases x with
  | none => exact (by decide : (0 : Fin 3) ≠ 2) hx
  | some x => exact (by decide : (1 : Fin 3) ≠ 2) hx

theorem epsilon_rel_zero (p : PrimeCongruence Monoid) : p.relation epsilon 0 := by
  have h : p.relation (epsilon * epsilon) (epsilon * 0) := by
    rw [epsilon_squared, mul_zero]
    exact p.relation.refl 0
  exact (p.cancel epsilon epsilon 0 h).elim id id

private theorem relation_iff (p : PrimeCongruence Monoid) (a b : Monoid) :
    p.relation a b ↔ reduction a = reduction b := by
  have h := epsilon_rel_zero p
  have hs := p.relation.symm h
  have hp := p.proper
  change ¬p.relation (0 : Monoid) (1 : Monoid) at hp
  change Fin 3 at a b
  fin_cases a <;> fin_cases b
  all_goals first
    | exact ⟨fun _ => rfl, fun _ => p.relation.refl _⟩
    | exact ⟨fun _ => rfl, fun _ => h⟩
    | exact ⟨fun _ => rfl, fun _ => hs⟩
    | apply iff_of_false _ (by decide)
  all_goals first
    | exact hp
    | exact fun bad => hp (p.relation.symm bad)
    | exact fun bad => hp (p.relation.trans hs bad)
    | exact fun bad => hp (p.relation.symm (p.relation.trans bad h))

instance : Subsingleton (PrimeCongruence Monoid) where
  allEq p q := PrimeCongruence.ext fun a b => (relation_iff p a b).trans (relation_iff q a b).symm

instance : Nonempty (PrimeCongruence Monoid) := ⟨PrimeCongruence.ofMap reduction⟩

private instance : Subsingleton (PrimeCongruence PointedCommMonCat.fieldOne.{0}) where
  allEq p q := by
    apply PrimeCongruence.ext
    intro a b
    cases a <;> cases b
    · exact ⟨fun _ => q.relation.refl _, fun _ => p.relation.refl _⟩
    · exact iff_of_false p.proper q.proper
    · exact iff_of_false (fun h => p.proper (p.relation.symm h)) (fun h => q.proper (q.relation.symm h))
    · exact ⟨fun _ => q.relation.refl _, fun _ => p.relation.refl _⟩

noncomputable def congruenceHomeomorph :
    PrimeCongruence Monoid ≃ₜ PrimeCongruence PointedCommMonCat.fieldOne.{0} where
  toEquiv := Equiv.ofBijective (PrimeCongruence.comap inclusion)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _q => ⟨Classical.choice inferInstance, Subsingleton.elim _ _⟩⟩
  continuous_toFun := PrimeCongruence.continuous_comap inclusion
  continuous_invFun := continuous_of_discreteTopology

theorem not_closed_immersion : ¬ IsClosedImmersion (affineMap inclusion) := by
  rw [affineMap_isClosedImmersion_iff]
  exact inclusion_not_surjective

noncomputable def schemeCongruenceHomeomorph :
    CongruencePoint (affine Monoid) ≃ₜ CongruencePoint (affine PointedCommMonCat.fieldOne.{0}) :=
  CongruencePoint.affineHomeomorph.trans (congruenceHomeomorph.trans CongruencePoint.affineHomeomorph.symm)

theorem schemeCongruenceHomeomorph_apply (p : CongruencePoint (affine Monoid)) :
    schemeCongruenceHomeomorph p = CongruencePoint.map (affineMap inclusion) p := by
  apply CongruencePoint.affineHomeomorph.injective
  simp only [schemeCongruenceHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact (CongruencePoint.toAffine_map inclusion p).symm

theorem closed_embedding_not_closed_immersion :
    Topology.IsClosedEmbedding (CongruencePoint.map (affineMap inclusion)) ∧
      ¬ IsClosedImmersion (affineMap inclusion) := by
  have eq : CongruencePoint.map (affineMap inclusion) = schemeCongruenceHomeomorph :=
    funext fun p => (schemeCongruenceHomeomorph_apply p).symm
  exact ⟨eq ▸ schemeCongruenceHomeomorph.isClosedEmbedding, not_closed_immersion⟩

end NagataVerification.SquareZeroExample
