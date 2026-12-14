import NagataVerification.Proposition4_3Projective

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X W P Z : PointedMonoidScheme.{u}}

/-- Restricting the schematic closure of a closed subscheme of an open
recovers that closed subscheme, including the cartesian square. -/
theorem isPullback_schematic_closure (c : X ⟶ W) (o : W ⟶ P)
    (hc : IsClosedImmersion c) [SheafedSpace.IsOpenImmersion o.val]
    (j : X ⟶ Z) (i : Z ⟶ P) (hi : IsClosedImmersion i)
    (dense : InjectiveOnSections j) (fac : j ≫ i = c ≫ o) : IsPullback j c i o := by
  let a := openBaseChangeFst i o
  let k := openBaseChangeSnd i o
  let sq := openBaseChange_isPullback i o
  have hk : IsClosedImmersion k := hi.baseChange sq
  have : Mono k := hk.mono
  obtain ⟨m,ma,mk⟩ := sq.exists_lift j c fac
  have one : IsPullback (𝟙 _) m j a :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa using ma.symm⟩
  have two : IsPullback (𝟙 _) m c k :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa using mk.symm⟩
  have : IsIso m := (hc.baseChange two).isIso_of_injectiveOnSections (dense.restrict_open one)
  have top : IsPullback m c k (𝟙 W) := IsPullback.of_horiz_isIso ⟨by simpa using mk⟩
  simpa only [ma,Category.id_comp] using top.paste_horiz sq
end NagataVerification.PointedMonoidScheme

namespace NagataVerification.ProjectiveSpace
open CategoryTheory Limits AlgebraicGeometry PointedMonoidScheme PointedMonoidSpectrum
universe u

/-- The projective compactification with the standard-chart identification
and the cartesian square appearing in Proposition 4.3. -/
theorem affine_projective_compactification_square
    {S : PointedMonoidScheme.{u}} (qs : IsQuasiSeparatedScheme S)
    {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] (a : affine A ⟶ S)
    [SheafedSpace.IsOpenImmersion a.val] (k : A →*₀ B) (hk : MonoidFiniteType k) :
    ∃ (n : ℕ) (q : HomogeneousPolynomial.Chart A (Coordinates.{u} n) none →*₀ B)
      (o : affine (HomogeneousPolynomial.Chart A (Coordinates.{u} n) none) ⟶
        relative (Coordinates.{u} n) S)
      (Z : PointedMonoidScheme.{u}) (j : affine B ⟶ Z)
      (c : Z ⟶ relative (Coordinates.{u} n) S),
      Function.Surjective q ∧ q.comp (PolynomialPointedMonoid.coefficient A _) = k ∧
      SheafedSpace.IsOpenImmersion o.val ∧
      Set.range o.val.hom.base =
        (toAbsolute _ S).val.hom.base ⁻¹' Set.range (absoluteChart _ none).val.hom.base ∩
        (projection _ S).val.hom.base ⁻¹' Set.range a.val.hom.base ∧
      o ≫ projection _ S = affineMap (PolynomialPointedMonoid.coefficient A _) ≫ a ∧
      IsPullback j (affineMap q) c o ∧ IsClosedImmersion (affineMap q) ∧
      IsClosedImmersion c ∧ IsSchematicallyDense j ∧ IsQuasiCompact j ∧
      IsProper (c ≫ projection _ S) ∧ j ≫ c ≫ projection _ S = affineMap k ≫ a := by
  obtain ⟨n,q,_,_,_,_,hq,over,_⟩ := affine_projective_compactification qs a k hk
  obtain ⟨o,ho,op,_,range⟩ := standardChart (Coordinates n) none a
  have hp := projection_isProper (Coordinates.{u} n) S
  have qc := (hp.1.isQuasiSeparated.source qs).isQuasiCompact_fromAffine (affineMap q ≫ o)
  have hq' := affineMap_isClosedImmersion q hq
  obtain ⟨Z,j,c,hc,dense,qj,fac,proper⟩ := compactification_of_locally_closed_immersion
    (affineMap q) o (projection _ S) hq' qc hp
  have coords : affineMap q ≫ affineMap (PolynomialPointedMonoid.coefficient A _) = affineMap k :=
    (Subtype.ext (affineSheafedSpaceMap_comp _ q).symm).trans (congrArg affineMap over)
  refine ⟨n,q,o,Z,j,c,hq,over,ho,range,op,
    isPullback_schematic_closure _ _ hq' _ _ hc dense.2 fac,hq',hc,dense,qj,proper,?_⟩
  rw [← Category.assoc,fac,Category.assoc,op,← Category.assoc,coords]
end NagataVerification.ProjectiveSpace
