import NagataVerification.Example4_11Ring
import NagataVerification.Construction2_26
import NagataVerification.Example4_11

set_option linter.style.header false

/-! # Example 4.11 — identifying the coordinate ring after realization

The contracted algebra of the monoid of the principal open D(b) is the
quotient of the polynomial ring in a over the Laurent polynomial ring in b
by the relation a(b−1) = 0. The isomorphism identifies both named generators.
-/

namespace NagataVerification.DenseValuativeRealization

open CategoryTheory PointedMonoidScheme
open PointedMonoidScheme.DenseValuativeExample (A)

noncomputable section

private abbrev x := DenseValuativeExample.a
private abbrev y := DenseValuativeExample.b

/-- The monoid of the affine chart D(b). -/
abbrev ChartMonoid := Localization.Away y

/-- The localized monoid represents the principal open in the example. -/
def chartIso : affine ChartMonoid ≅ DenseValuativeExample.Y :=
  principalOpenIso y (Localization.Away.monoidOf y)

private abbrev loc : A →*₀ ChartMonoid := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf y)

variable (k : Type) [CommRing k]

/-- The multiplicative coordinates in the actual contracted monoid algebra. -/
def monoidA : PointedMonoidAlgebra k ChartMonoid := PointedMonoidAlgebra.monomial k _ (loc x)
def monoidB : PointedMonoidAlgebra k ChartMonoid := PointedMonoidAlgebra.monomial k _ (loc y)

theorem monoidB_isUnit : IsUnit (monoidB k) :=
  ((Localization.Away.monoidOf y).map_units ⟨y,Submonoid.mem_powers y⟩).map
    (PointedMonoidAlgebra.monomial k ChartMonoid)

theorem monoidA_mul_monoidB : monoidA k * monoidB k = monoidA k := by
  change PointedMonoidAlgebra.monomial k ChartMonoid (loc x) *
    PointedMonoidAlgebra.monomial k ChartMonoid (loc y) = _
  rw [← map_mul, ← map_mul, DenseValuativeExample.mul_eq]
  rfl

variable {R : Type} [CommRing R] [Algebra k R]

/-- The two coordinates determine every homomorphism from the contracted algebra. -/
theorem monoidAlgebra_hom_ext {f g : PointedMonoidAlgebra k ChartMonoid →ₐ[k] R}
    (hx : f (monoidA k) = g (monoidA k)) (hy : f (monoidB k) = g (monoidB k)) : f = g := by
  let m := PointedMonoidAlgebra.monomial k ChartMonoid
  let F := f.toRingHom.toMonoidWithZeroHom.comp m
  let G := g.toRingHom.toMonoidWithZeroHom.comp m
  have equal : F.comp loc = G.comp loc := DenseValuativeExample.hom_ext hx hy
  have same := PointedMonoidSpectrum.localization_hom_ext (Localization.Away.monoidOf y) F G
    (fun z => DFunLike.congr_fun equal z)
  exact PointedMonoidAlgebra.hom_ext k (fun z => DFunLike.congr_fun same z)

/-- The Laurent coordinate is invertible in the proposed quotient. -/
theorem b_isUnit : IsUnit (b k) := ((LaurentPolynomial.isUnit_T 1).map
  (Polynomial.C : LaurentPolynomial k →+* Ambient k)).map (Ideal.Quotient.mk _)

private theorem ab_eq : a k * b k = a k := by
  have h := a_mul_b_sub_one k
  rwa [mul_sub, mul_one, sub_eq_zero] at h

private def evalA : A →*₀ CoordinateRing k :=
  (DenseValuativeExample.presentation (a k) (b k) (ab_eq k)).choose

private theorem evalA_a : evalA k x = a k :=
  (DenseValuativeExample.presentation (a k) (b k) (ab_eq k)).choose_spec.1.1

private theorem evalA_b : evalA k y = b k :=
  (DenseValuativeExample.presentation (a k) (b k) (ab_eq k)).choose_spec.1.2

private theorem evalA_units (d : Submonoid.powers y) : IsUnit (evalA k d) := by
  obtain ⟨n, hn⟩ := d.property
  rw [← hn, map_pow, evalA_b]
  exact (b_isUnit k).pow _

private def evalChart : ChartMonoid →*₀ CoordinateRing k :=
  (Localization.Away.monoidOf y).lift₀ (evalA k) (evalA_units k)

private theorem evalChart_loc (z : A) : evalChart k (loc z) = evalA k z :=
  Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf y) (g := (evalA k).toMonoidHom) (evalA_units k) z

private def toCoordinates : PointedMonoidAlgebra k ChartMonoid →ₐ[k] CoordinateRing k :=
  PointedMonoidAlgebra.lift k (evalChart k)

private theorem toCoordinates_monoidA : toCoordinates k (monoidA k) = a k :=
  (PointedMonoidAlgebra.lift_monomial _ _ _).trans ((evalChart_loc k _).trans (evalA_a k))

private theorem toCoordinates_monoidB : toCoordinates k (monoidB k) = b k :=
  (PointedMonoidAlgebra.lift_monomial _ _ _).trans ((evalChart_loc k _).trans (evalA_b k))

private abbrev ambientQuotient : Ambient k →+* CoordinateRing k := Ideal.Quotient.mk _

/-- The two coordinates also determine a homomorphism from the polynomial presentation. -/
theorem coordinateRing_hom_ext {f g : CoordinateRing k →ₐ[k] R}
    (hx : f (a k) = g (a k)) (hy : f (b k) = g (b k)) : f = g := by
  let F := f.toRingHom.comp (ambientQuotient k)
  let G := g.toRingHom.comp (ambientQuotient k)
  have eq : F = G := by
    apply Polynomial.ringHom_ext' _ hx
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
      exact (f.commutes t).trans (g.commutes t).symm
    · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
      exact hy
  ext1 r
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact RingHom.congr_fun eq p

private def fromAmbientRing : Ambient k →+* PointedMonoidAlgebra k ChartMonoid :=
  Polynomial.eval₂RingHom
    (LaurentPolynomial.eval₂ (algebraMap k _) (monoidB_isUnit k).unit) (monoidA k)

private def fromAmbient : Ambient k →ₐ[k] PointedMonoidAlgebra k ChartMonoid where
  __ := fromAmbientRing k
  commutes' t := by
    change fromAmbientRing k (Polynomial.C (LaurentPolynomial.C t)) = _
    simp [fromAmbientRing,LaurentPolynomial.eval₂_C]

private theorem fromAmbient_X : fromAmbient k Polynomial.X = monoidA k := by
  change fromAmbientRing k Polynomial.X = _
  simp [fromAmbientRing]

private theorem fromAmbient_T :
    fromAmbient k (Polynomial.C (LaurentPolynomial.T 1)) = monoidB k := by
  change fromAmbientRing k _ = _
  simp [fromAmbientRing,LaurentPolynomial.eval₂_T]

private def fromCoordinates : CoordinateRing k →ₐ[k] PointedMonoidAlgebra k ChartMonoid := by
  apply Ideal.Quotient.liftₐ _ (fromAmbient k)
  intro z hz
  have le : Ideal.span {Polynomial.X * Polynomial.C (delta k)} ≤
      RingHom.ker (fromAmbient k).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    change fromAmbient k _ = 0
    rw [map_mul,fromAmbient_X,delta,map_sub,map_one,map_sub,fromAmbient_T,map_one,
      mul_sub,mul_one,monoidA_mul_monoidB,sub_self]
  exact le hz

private theorem fromCoordinates_a : fromCoordinates k (a k) = monoidA k := fromAmbient_X k

private theorem fromCoordinates_b : fromCoordinates k (b k) = monoidB k := fromAmbient_T k

/-- The realized chart is precisely k[a,b,b⁻¹]/(a(b−1)), via an isomorphism
taking the monomials for a and b to the displayed coordinates. -/
def coordinateEquiv : PointedMonoidAlgebra k ChartMonoid ≃ₐ[k] CoordinateRing k :=
  AlgEquiv.ofAlgHom (toCoordinates k) (fromCoordinates k)
    (coordinateRing_hom_ext k ((congrArg _ (fromCoordinates_a k)).trans (toCoordinates_monoidA k))
      ((congrArg _ (fromCoordinates_b k)).trans (toCoordinates_monoidB k)))
    (monoidAlgebra_hom_ext k ((congrArg _ (toCoordinates_monoidA k)).trans (fromCoordinates_a k))
      ((congrArg _ (toCoordinates_monoidB k)).trans (fromCoordinates_b k)))

@[simp] theorem coordinateEquiv_monoidA : coordinateEquiv k (monoidA k) = a k := toCoordinates_monoidA k
@[simp] theorem coordinateEquiv_monoidB : coordinateEquiv k (monoidB k) = b k := toCoordinates_monoidB k

end
end NagataVerification.DenseValuativeRealization
