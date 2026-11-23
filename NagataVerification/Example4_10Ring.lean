import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option linter.style.header false

/-! # The ordinary affine ring in Example 4.10 -/

namespace NagataVerification.DenseValuativeRealization

variable (k : Type*) [CommRing k]

noncomputable section

/-- Laurent coefficients in b, and a polynomial variable a. -/
abbrev Ambient := Polynomial (LaurentPolynomial k)

def delta : LaurentPolynomial k := LaurentPolynomial.T (1 : ℤ) - 1

/-- The coordinate ring of the ordinary open Y over k. -/
abbrev CoordinateRing := Ambient k ⧸
  Ideal.span {Polynomial.X * Polynomial.C (delta k)}

def a : CoordinateRing k := Ideal.Quotient.mk _ Polynomial.X

def b : CoordinateRing k :=
  Ideal.Quotient.mk _ (Polynomial.C (LaurentPolynomial.T (1 : ℤ)))

theorem b_sub_one : b k - 1 = Ideal.Quotient.mk _ (Polynomial.C (delta k)) := by
  let q : Ambient k →+* CoordinateRing k := Ideal.Quotient.mk _
  change q (Polynomial.C (LaurentPolynomial.T (1 : ℤ))) - 1 =
      q (Polynomial.C (LaurentPolynomial.T (1 : ℤ) - 1))
  simp only [map_sub, map_one]

theorem a_mul_b_sub_one : a k * (b k - 1) = 0 := by
  rw [b_sub_one, a, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

end
end NagataVerification.DenseValuativeRealization
