import NagataVerification.Proposition3_17
import NagataVerification.Proposition4_3

set_option linter.style.header false

/-! # Proposition 4.3 — affine compactification inside relative projective space

The schematic image lies in the specified projective space, and the finite
generating family gives the closed embedding into its distinguished affine
chart over the chosen open of the base.
-/

namespace NagataVerification.ProjectiveSpace

open CategoryTheory Limits PointedMonoidScheme PointedMonoidSpectrum AlgebraicGeometry
universe u

/-- The homogeneous variables `T₀,…,Tₙ`; `none` indexes `T₀`. -/
abbrev Coordinates (n : ℕ) := Option (ULift.{u} (Fin n))

/-- The standard coordinate presentation of the affine source over its base. -/
private theorem distinguished_quotient {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (k : A →*₀ B) (hk : MonoidFiniteType k) :
    ∃ (n : ℕ) (q : HomogeneousPolynomial.Chart A (Coordinates.{u} n) none →*₀ B),
      q.comp (PolynomialPointedMonoid.coefficient A _) = k ∧ Function.Surjective q := by
  obtain ⟨n,v,gen⟩ := hk
  let w : {j : Coordinates.{u} n // j ≠ none} → B
    | ⟨some t,_⟩ => v t.down
    | ⟨none,h⟩ => (h rfl).elim
  have hw : Set.range w = Set.range v := by
    ext x
    constructor
    · rintro ⟨⟨j,h⟩,rfl⟩
      cases j with
      | none => exact (h rfl).elim
      | some t => exact ⟨t.down,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨⟨some (ULift.up t),Option.some_ne_none _⟩,rfl⟩
  refine ⟨n,PolynomialPointedMonoid.eval k w,
    MonoidWithZeroHom.ext (PolynomialPointedMonoid.eval_coefficient _ _),?_⟩
  apply (MonoidHom.mrange_eq_top (f := (PolynomialPointedMonoid.eval k w).toMonoidHom)).mp
  rw [PolynomialPointedMonoid.range_eval,hw,gen]

/-- Proposition 4.3. The projective schematic closure of a finite type affine
over an affine open is proper over the base and contains the original affine
as a quasi-compact schematically dense open. A quasi-separated base suffices. -/
theorem affine_projective_compactification {S : PointedMonoidScheme.{u}} (qs : IsQuasiSeparatedScheme S)
    {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] (a : affine A ⟶ S)
    [SheafedSpace.IsOpenImmersion a.val] (k : A →*₀ B) (hk : MonoidFiniteType k) :
    ∃ (n : ℕ) (q : HomogeneousPolynomial.Chart A (Coordinates.{u} n) none →*₀ B)
      (o : affine (HomogeneousPolynomial.Chart A (Coordinates.{u} n) none) ⟶ relative (Coordinates.{u} n) S)
      (Z : PointedMonoidScheme.{u}) (j : affine B ⟶ Z) (c : Z ⟶ relative (Coordinates.{u} n) S),
      Function.Surjective q ∧ q.comp (PolynomialPointedMonoid.coefficient A _) = k ∧
      SheafedSpace.IsOpenImmersion o.val ∧ IsSchematicImage (affineMap q ≫ o) j c ∧
      IsClosedImmersion c ∧ IsSchematicallyDense j ∧ IsQuasiCompact j ∧
      IsProper (c ≫ projection _ S) ∧ j ≫ c ≫ projection _ S = affineMap k ≫ a := by
  obtain ⟨n,q,over,hq⟩ := distinguished_quotient k hk
  obtain ⟨o,ho,op,_,_⟩ := standardChart (Coordinates n) none a
  have hp := projection_isProper (Coordinates.{u} n) S
  have qc := (hp.1.isQuasiSeparated.source qs).isQuasiCompact_fromAffine (affineMap q ≫ o)
  obtain ⟨Z,j,c,hc,dense,qj,fac,proper⟩ := compactification_of_locally_closed_immersion
    (affineMap q) o (projection _ S) (affineMap_isClosedImmersion q hq) qc hp
  have coords : affineMap q ≫ affineMap (PolynomialPointedMonoid.coefficient A _) = affineMap k :=
    (Subtype.ext (affineSheafedSpaceMap_comp _ q).symm).trans (congrArg affineMap over)
  refine ⟨n,q,o,Z,j,c,hq,over,ho,fac ▸ dense.2.isSchematicImage c hc,hc,dense,qj,proper,?_⟩
  rw [← Category.assoc,fac,Category.assoc,op,← Category.assoc,coords]

end NagataVerification.ProjectiveSpace
