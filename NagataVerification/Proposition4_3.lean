import NagataVerification.Construction2_30Gluing
import NagataVerification.Proposition4_3Ambient
import NagataVerification.Definition2_27Geometry

set_option linter.style.header false

/-!
# Proposition 4.3 — compactifying affine schemes

Schematic closure in a proper ambient scheme compactifies every affine
source locally of finite type over a quasi-separated base.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X W P Z S : PointedMonoidScheme.{u}}

/-- A closed immersion injective on sections is an isomorphism. -/
theorem IsClosedImmersion.isIso_of_injectiveOnSections {i : X ⟶ Z} (hi : IsClosedImmersion i)
    (dense : InjectiveOnSections i) : IsIso i := by
  have : Mono i := hi.mono
  obtain ⟨r,hr,_⟩ := dense.factor_closed (𝟙 Z) i hi (𝟙 X) (by simp)
  exact ⟨r,(cancel_mono i).mp (by rw [Category.assoc,hr,Category.comp_id,Category.id_comp]),hr⟩

/-- In a schematically dominant closed factorization of a locally closed immersion,
the source is an open subscheme of its schematic image. -/
theorem isOpenImmersion_into_schematic_closure (c : X ⟶ W) (o : W ⟶ P)
    (hc : IsClosedImmersion c) [SheafedSpace.IsOpenImmersion o.val]
    (l : X ⟶ Z) (i : Z ⟶ P) (hi : IsClosedImmersion i) (hl : InjectiveOnSections l)
    (fac : l ≫ i = c ≫ o) : IsOpenImmersion l := by
  let a := openBaseChangeFst i o
  let k := openBaseChangeSnd i o
  let sq := openBaseChange_isPullback i o
  have hk : IsClosedImmersion k := hi.baseChange sq
  have : Mono k := hk.mono
  obtain ⟨m,ma,mk⟩ := sq.exists_lift l c fac
  have one : IsPullback (𝟙 _) m l a := IsPullback.of_horiz_isIso_mono ⟨by simpa using ma.symm⟩
  have two : IsPullback (𝟙 _) m c k := IsPullback.of_horiz_isIso_mono ⟨by simpa using mk.symm⟩
  have := (hc.baseChange two).isIso_of_injectiveOnSections (hl.restrict_open one)
  have : IsIso m.val := forgetToSheafedSpace.map_isIso m
  rw [← ma]
  exact inferInstanceAs (SheafedSpace.IsOpenImmersion (m.val ≫ a.val))

/-- Schematic closure gives a compactification over the same base for any
quasi-compact locally closed immersion in a proper ambient scheme. -/
theorem compactification_of_locally_closed_immersion (c : X ⟶ W) (o : W ⟶ P) (p : P ⟶ S)
    (hc : IsClosedImmersion c) [SheafedSpace.IsOpenImmersion o.val] (hq : IsQuasiCompact (c ≫ o))
    (hp : IsProper p) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (i : Z ⟶ P), IsClosedImmersion i ∧
      IsSchematicallyDense j ∧ IsQuasiCompact j ∧ j ≫ i = c ≫ o ∧ IsProper (i ≫ p) := by
  obtain ⟨Z,j,i,img,dense⟩ := exists_schematicImage (c ≫ o) hq
  have : Mono i := img.closed.mono
  have sq : IsPullback (𝟙 _) j (c ≫ o) i := IsPullback.of_horiz_isIso_mono ⟨by simpa using img.fac.symm⟩
  exact ⟨Z,j,i,img.closed,⟨isOpenImmersion_into_schematic_closure c o hc j i img.closed dense img.fac,dense⟩,
    hq.baseChange sq,img.fac,img.closed.isProper.comp hp⟩

/-- For a finite-type affine scheme over an affine open, take its schematic
closure in the base change of the proper monomial blowup fiber. -/
theorem affine_compactification_over_open (qs : IsQuasiSeparatedScheme S)
    {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (i : affine A ⟶ S) [SheafedSpace.IsOpenImmersion i.val] (k : A →*₀ B) (hk : MonoidFiniteType k) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : affine B ⟶ Z) (p : Z ⟶ S),
      IsSchematicallyDense j ∧ IsQuasiCompact j ∧ IsProper p ∧ j ≫ p = affineMap k ≫ i := by
  obtain ⟨n,e,he,surj⟩ := (monoidFiniteType_iff_polynomial_quotient k).mp hk
  obtain ⟨P,o,p,ho,hp,op⟩ := exists_proper_ambient_for_polynomial_chart (ULift.{u} (Fin n)) i
  have qc := (hp.1.isQuasiSeparated.source qs).isQuasiCompact_fromAffine (affineMap e ≫ o)
  obtain ⟨Z,j,l,_,dense,qj,fac,proper⟩ := compactification_of_locally_closed_immersion
    (affineMap e) o p (affineMap_isClosedImmersion e surj) qc hp
  have coords : affineMap e ≫ affineMap (PolynomialPointedMonoid.coefficient A _) = affineMap k :=
    (Subtype.ext (affineSheafedSpaceMap_comp _ e).symm).trans (congrArg affineMap he)
  refine ⟨Z,j,l ≫ p,dense,qj,proper,?_⟩
  rw [← Category.assoc,fac,Category.assoc,op,← Category.assoc,coords]

/-- A morphism from an empty pointed monoid scheme is proper. -/
theorem isProper_of_empty_source (f : X ⟶ S) (empty : IsEmpty X.toSheafedSpace) : IsProper f := by
  have : Mono f := ⟨fun a b _ => by
    apply hom_ext_affine_opens
    intro A i _
    cases subsingleton_or_nontrivial A with
    | inl _ => exact emptyAffine_hom_ext _ _
    | inr _ => exact (empty.false ((i ≫ a).val.hom.base maximalPoint)).elim⟩
  have qc : IsQuasiCompact f := by
    intro V _ _
    have e : f.val.hom.base ⁻¹' V = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x _ => (empty.false x).elim)
    rw [e]
    exact isCompact_empty
  have hv : HasValuativeExistence f := by
    intro R K _ _ _ _ _ a _
    exact (empty.false (a.val.hom.base maximalPoint)).elim
  exact ⟨isSeparated_of_mono f,⟨fun x => (empty.false x).elim,qc⟩,hv.isUniversallyClosed qc⟩

/-- Every locally finite-type morphism with affine source over a quasi-separated
base has a schematically dense proper compactification over that base. -/
theorem affine_compactification {X S : PointedMonoidScheme.{u}} (f : X ⟶ S) (aff : IsAffine X)
    (hf : LocallyOfFiniteType f) (qs : IsQuasiSeparatedScheme S) :
    ∃ (Z : PointedMonoidScheme.{u}) (j : X ⟶ Z) (p : Z ⟶ S),
      IsSchematicallyDense j ∧ IsQuasiCompact j ∧ IsProper p ∧ j ≫ p = f := by
  obtain ⟨B,⟨b⟩⟩ := aff
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    have empty : IsEmpty X.toSheafedSpace :=
      ⟨fun x => (spectrum_isEmpty_of_subsingleton (A := B)).false (b.inv.val.hom.base x)⟩
    exact ⟨X,𝟙 _,f,⟨inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 X.toSheafedSpace)),
      injectiveOnSections_of_isIso _⟩,(isClosedImmersion_of_isIso (𝟙 X)).isQuasiCompact,
      isProper_of_empty_source f empty,Category.id_comp f⟩
  | inr _ =>
    obtain ⟨A,i,hi,x,hx⟩ := exists_affineChart S ((b.hom ≫ f).val.hom.base maximalPoint)
    obtain ⟨r,fac⟩ := affine_factors_open (b.hom ≫ f) i ⟨x,hx⟩
    let k := coordinateMap r.val
    have eq : affineMap k = r := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ r.property)
    have : IsIso b.hom.val := (forgetToSheafedSpace.mapIso b).isIso_hom
    have : IsIso b.inv.val := (forgetToSheafedSpace.mapIso b).isIso_inv
    have hk := hf.affine_pair b.hom i k (by rw [eq,fac])
    obtain ⟨Z,j,p,dense,qj,hp,over⟩ := affine_compactification_over_open qs i k hk
    have hj : SheafedSpace.IsOpenImmersion j.val := dense.1
    refine ⟨Z,b.inv ≫ j,p,⟨inferInstanceAs (SheafedSpace.IsOpenImmersion (b.inv.val ≫ j.val)),
      (injectiveOnSections_of_isIso b.inv).comp dense.2⟩,
      (isClosedImmersion_of_isIso b.inv).isQuasiCompact.comp qj,hp,?_⟩
    rw [Category.assoc,over,eq,fac,b.inv_hom_id_assoc]

end NagataVerification.PointedMonoidScheme
