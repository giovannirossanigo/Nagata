import Mathlib.GroupTheory.MonoidLocalization.Away
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero

set_option linter.style.header false

/-! # Gradings of pointed commutative monoids and degree-zero affine charts

Only nonzero elements have a unique degree. This convention allows
nontrivial zero divisors and permits zero as a homogeneous numerator of
any prescribed degree.
-/

namespace NagataVerification

/-- An additive natural-number grading on the nonzero elements of a
pointed monoid, compatible with every multiplication of nonzero result. -/
structure MonoidGrading (R : Type*) [CommMonoidWithZero R] where
  degree : {x : R // x ≠ 0} → ℕ
  degree_one : ∀ h, degree ⟨1,h⟩ = 0
  degree_mul : ∀ x y (h : x * y ≠ 0), degree ⟨x * y,h⟩ =
    degree ⟨x,left_ne_zero_of_mul h⟩ + degree ⟨y,right_ne_zero_of_mul h⟩

namespace MonoidGrading

variable {R : Type*} [CommMonoidWithZero R] (G : MonoidGrading R)

/-- Zero belongs to every homogeneous piece. -/
def Homogeneous (n : ℕ) (x : R) : Prop := ∀ h : x ≠ 0, G.degree ⟨x,h⟩ = n

theorem homogeneous_zero (n : ℕ) : G.Homogeneous n 0 := fun h => (h rfl).elim

theorem homogeneous_one : G.Homogeneous 0 1 := G.degree_one

theorem Homogeneous.mul {n m : ℕ} {x y : R} (hx : G.Homogeneous n x)
    (hy : G.Homogeneous m y) : G.Homogeneous (n + m) (x * y) := by
  intro h
  rw [G.degree_mul x y h,hx _,hy _]

theorem Homogeneous.pow {d : ℕ} {x : R} (hx : G.Homogeneous d x) (n : ℕ) :
    G.Homogeneous (n*d) (x^n) := by
  induction n with
  | zero => simpa using G.homogeneous_one
  | succ n ih => simpa only [Nat.succ_mul,pow_succ] using Homogeneous.mul G ih hx

/-- The map to the ordinary localization away from f, preserving its absorbing zero. -/
abbrev awayHom (f : R) : R →*₀ Localization.Away f :=
  MonoidWithZeroHom.ofClass (Localization.Away.monoidOf f)

/-- Fractions with homogeneous numerator of degree n*d and denominator f^n. -/
def degreeZeroChart (f : R) (d : ℕ) : Submonoid (Localization.Away f) where
  carrier := {z | ∃ n x, G.Homogeneous (n*d) x ∧ z * (awayHom f f)^n = awayHom f x}
  one_mem' := ⟨0,1,by simpa using G.homogeneous_one,by simp⟩
  mul_mem' := by
    rintro z w ⟨n,x,hx,hz⟩ ⟨m,y,hy,hw⟩
    refine ⟨n+m, x*y, by simpa only [Nat.add_mul] using Homogeneous.mul G hx hy, ?_⟩
    rw [pow_add, mul_mul_mul_comm, hz, hw,map_mul]

/-- Coordinate monoid of the affine homogeneous chart. -/
abbrev DegreeZeroChart (f : R) (d : ℕ) := ↥(G.degreeZeroChart f d)

instance (f : R) (d : ℕ) : CommMonoidWithZero (G.DegreeZeroChart f d) where
  __ := (G.degreeZeroChart f d).toCommMonoid
  zero := ⟨0,0,0,G.homogeneous_zero _,by simp⟩
  mul_zero z := Subtype.ext (mul_zero z.val)
  zero_mul z := Subtype.ext (zero_mul z.val)

def chartInclusion (f : R) (d : ℕ) : G.DegreeZeroChart f d →*₀ Localization.Away f where
  __ := (G.degreeZeroChart f d).subtype
  map_zero' := rfl

end MonoidGrading
end NagataVerification
