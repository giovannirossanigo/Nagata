import NagataVerification.Construction2_39Grading

set_option linter.style.header false

/-! # Coefficients and the zero-degree part of the graded Rees monoid -/

namespace NagataVerification.ReesMonoid

variable {A : Type*} [CommMonoidWithZero A] (S : Set A)

/-- Include the entire coefficient monoid into degree zero. -/
def constantTerm : A →* Term S where
  toFun a := ⟨(a, Multiplicative.ofAdd 0), Set.mem_univ a⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def constant : A →*₀ Graded S where
  __ := (ofTerm S).comp (constantTerm S)
  map_zero' := rfl

private def forgetDegree : Term S →* A where
  toFun p := p.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluate the graded monoid at z=1. -/
def evaluate : Graded S →*₀ A where
  __ := (wedgeRelation S).lift (forgetDegree S) (fun _ _ h => h.1)
  map_zero' := rfl

@[simp] theorem evaluate_term (p : Term S) : evaluate S (ofTerm S p) = p.val.1 := rfl

@[simp] theorem evaluate_constant (a : A) : evaluate S (constant S a) = a := rfl

theorem homogeneous_constant (a : A) : (grading S).Homogeneous 0 (constant S a) :=
  homogeneous_ofTerm S (constantTerm S a)

/-- Every degree-zero homogeneous class is uniquely the class of a coefficient. -/
theorem homogeneous_zero_iff {x : Graded S} :
    (grading S).Homogeneous 0 x ↔ constant S (evaluate S x) = x := by
  obtain ⟨p,rfl⟩ := (Con.mk'_surjective (c := wedgeRelation S)) x
  constructor
  · intro h
    apply (ofTerm_eq_iff S (constantTerm S p.val.1) p).mpr
    refine ⟨rfl, fun hn => ?_⟩
    have hne : ofTerm S p ≠ 0 := fun h => hn ((ofTerm_eq_zero_iff S p).mp h)
    exact (h hne).symm.trans (homogeneous_ofTerm S p hne)
  · intro h
    exact h ▸ homogeneous_constant S (evaluate S (ofTerm S p))

end NagataVerification.ReesMonoid
