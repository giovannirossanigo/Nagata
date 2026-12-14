import NagataVerification.Lemma4_8

set_option linter.style.header false

/-! # Construction 2.39 — the homogeneous Rees monoid and its standard affine charts

The pointed Rees monoid is the wedge of the powers of the ideal in their
respective degrees. We construct its principal localization at a generator
of degree one and identify its degree-zero part with the algebra used to glue
the blowup charts. The calculation permits zero divisors in the coefficients.
-/

namespace NagataVerification.ReesMonoid

variable {A : Type*} [CommMonoidWithZero A] (S : Set A)

abbrev Term := homogeneousReesFractions S

private def coeff (p : Term S) : A := p.val.1
private def deg (p : Term S) : ℕ := p.val.2.toAdd

/-- Homogeneous monomials in different degrees coincide exactly at zero. -/
def wedgeRelation : Con (Term S) where
  r p q := coeff S p = coeff S q ∧ (coeff S p ≠ 0 → deg S p = deg S q)
  iseqv := {
    refl := fun _ => ⟨rfl, fun _ => rfl⟩
    symm := fun h => ⟨h.1.symm, fun hn => (h.2 (h.1.symm ▸ hn)).symm⟩
    trans := fun h k => ⟨h.1.trans k.1, fun hn => (h.2 hn).trans (k.2 (h.1 ▸ hn))⟩ }
  mul' := by
    intro p q r s hp hr
    refine ⟨congrArg₂ (· * ·) hp.1 hr.1, ?_⟩
    change coeff S p * coeff S r ≠ 0 → deg S p + deg S r = deg S q + deg S s
    intro h
    exact congrArg₂ (· + ·) (hp.2 (fun z => h (by rw [z, zero_mul])))
      (hr.2 (fun z => h (by rw [z, mul_zero])))

/-- The pointed monoid obtained by wedging the homogeneous ideal powers. -/
abbrev Graded := (wedgeRelation S).Quotient

abbrev ofTerm : Term S →* Graded S := (wedgeRelation S).mk'

private def zeroTerm : Term S := ⟨(0, Multiplicative.ofAdd 0), Set.mem_univ 0⟩

instance : CommMonoidWithZero (Graded S) where
  __ := (inferInstance : CommMonoid (wedgeRelation S).Quotient)
  zero := ofTerm S (zeroTerm S)
  zero_mul x := by
    obtain ⟨p, rfl⟩ := (Con.mk'_surjective (c := wedgeRelation S)) x
    change ofTerm S (zeroTerm S * p) = ofTerm S (zeroTerm S)
    apply (wedgeRelation S).eq.mpr
    exact ⟨zero_mul _, fun hn => False.elim (hn (zero_mul _))⟩
  mul_zero x := by
    obtain ⟨p, rfl⟩ := (Con.mk'_surjective (c := wedgeRelation S)) x
    change ofTerm S (p * zeroTerm S) = ofTerm S (zeroTerm S)
    apply (wedgeRelation S).eq.mpr
    exact ⟨mul_zero _, fun hn => False.elim (hn (mul_zero _))⟩

/-- The class of a homogeneous element of degree one. -/
def genTerm (u : S) : Term S :=
  ⟨(u.val, Multiplicative.ofAdd 1), by
    change u.val ∈ reesCoefficients S 1
    rw [reesCoefficients_one]
    exact SemigroupIdeal.subset_closure u.property⟩

abbrev gen (u : S) : Graded S := ofTerm S (genTerm S u)

theorem ofTerm_eq_iff (p q : Term S) :
    ofTerm S p = ofTerm S q ↔ p.val.1 = q.val.1 ∧
      (p.val.1 ≠ 0 → p.val.2.toAdd = q.val.2.toAdd) := (wedgeRelation S).eq

/-- Send a homogeneous numerator of degree n to its quotient by (uz)^n. -/
noncomputable def homogeneousFraction (u : S) : Term S →* Localization.Away (gen S u) where
  toFun p := (Localization.Away.monoidOf (gen S u)).mk' (ofTerm S p)
    ((⟨gen S u, Submonoid.mem_powers _⟩ : Submonoid.powers (gen S u)) ^ deg S p)
  map_one' := by
    change (Localization.Away.monoidOf _).mk' ((ofTerm S) 1) (_ ^ 0) = 1
    rw [pow_zero, map_one, Submonoid.LocalizationMap.mk'_one, map_one]
  map_mul' p q := by
    change (Localization.Away.monoidOf _).mk' ((ofTerm S) (p * q)) (_ ^ (deg S p + deg S q)) = _
    rw [pow_add, map_mul, Submonoid.LocalizationMap.mk'_mul]

/-- Degree-zero elements in the localized Rees monoid. -/
noncomputable abbrev degreeZero (u : S) := MonoidHom.mrange (homogeneousFraction S u)

private theorem cross_eq (u : S) (p q : Term S) (k : ℕ) :
    gen S u ^ k * (gen S u ^ deg S q * ofTerm S p) =
      gen S u ^ k * (gen S u ^ deg S p * ofTerm S q) ↔
    (u : A) ^ k * ((u : A) ^ deg S q * p.val.1) =
      (u : A) ^ k * ((u : A) ^ deg S p * q.val.1) := by
  change (ofTerm S (genTerm S u)) ^ k * (_ ^ _ * _) =
    (ofTerm S (genTerm S u)) ^ k * (_ ^ _ * _) ↔ _
  simp only [← map_pow, ← map_mul, ofTerm_eq_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun _ => ?_⟩
    change k * 1 + (deg S q * 1 + deg S p) = k * 1 + (deg S p * 1 + deg S q)
    omega

private noncomputable abbrev evaluated (u : S) :=
  reesFractionEvaluation (Localization.Away.monoidOf (u : A))
    ⟨(u : A), Submonoid.mem_powers _⟩ S

theorem kernel_eq (u : S) :
    Con.ker (homogeneousFraction S u) = Con.ker (evaluated S u) := by
  ext p q
  change (homogeneousFraction S u p = homogeneousFraction S u q ↔
    Con.ker (reesFractionEvaluation (Localization.Away.monoidOf (u : A)) _ S) p q)
  rw [reesFractionEvaluation_ker]
  exact (homogeneous_fraction_eq_iff (gen S u) (Localization.Away.monoidOf _)
    (ofTerm S p) (ofTerm S q) (deg S p) (deg S q)).trans <|
    exists_congr (fun k => cross_eq S u p q k)

/-- The degree-zero part inside the actual principal localization of the graded
Rees monoid is the affine fraction algebra of the blowup chart. -/
noncomputable def degreeZeroEquiv (u : S) :
    degreeZero S u ≃* blowupChart (Localization.Away.monoidOf (u : A))
      ⟨(u : A), Submonoid.mem_powers _⟩ S :=
  (Con.quotientKerEquivRange (homogeneousFraction S u)).symm.trans
    ((Con.congr (MulEquiv.refl _) (by
      apply Con.ext
      intro p q
      exact Con.ext_iff.mp (kernel_eq S u) p q)).trans
      (reesDegreeZeroEquivChart (Localization.Away.monoidOf (u : A)) _ S))

/-- Homogeneous fractions are sent to the ordinary fractions with the same coefficients. -/
theorem degreeZeroEquiv_fraction (u : S) (p : Term S) :
    ((degreeZeroEquiv S u ((homogeneousFraction S u).mrangeRestrict p)) :
      Localization.Away (u : A)) = evaluated S u p := by
  have h : (homogeneousFraction S u).mrangeRestrict p =
      Con.quotientKerEquivRange (homogeneousFraction S u) ((Con.ker (homogeneousFraction S u)).mk' p) := rfl
  rw [h]
  change (((reesDegreeZeroEquivChart _ _ _)
      ((Con.congr _ _) ((Con.quotientKerEquivRange _).symm ((Con.quotientKerEquivRange _) _)))).val) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

private theorem fraction_zero (u : S) : homogeneousFraction S u (zeroTerm S) = 0 := by
  change (Localization.Away.monoidOf (gen S u)).mk' 0 (_ ^ 0) = 0
  rw [pow_zero, Submonoid.LocalizationMap.mk'_one, map_zero]

noncomputable instance (u : S) : CommMonoidWithZero (degreeZero S u) where
  __ := (inferInstance : CommMonoid (degreeZero S u))
  zero := ⟨0, zeroTerm S, fraction_zero S u⟩
  zero_mul x := Subtype.ext (zero_mul x.val)
  mul_zero x := Subtype.ext (mul_zero x.val)

end NagataVerification.ReesMonoid
