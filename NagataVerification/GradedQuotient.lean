import NagataVerification.MonoidGrading
import NagataVerification.Proposition3_10
import NagataVerification.Construction2_30Gluing

set_option linter.style.header false

/-! # Degree-zero localization of a graded quotient

A surjective graded homomorphism induces a surjection on every corresponding
homogeneous chart. The proof works with zero divisors and homogeneous elements
of any positive degree.
-/

namespace NagataVerification.MonoidGrading

open CategoryTheory AlgebraicGeometry PointedMonoidScheme
universe u
variable {R S : Type u} [CommMonoidWithZero R] [CommMonoidWithZero S]
    (G : MonoidGrading R) (H : MonoidGrading S)

/-- A homomorphism preserves every homogeneous piece, including the shared zero. -/
def PreservesDegree (q : R →*₀ S) : Prop :=
  ∀ {n x}, G.Homogeneous n x → H.Homogeneous n (q x)

theorem exists_homogeneous_preimage (q : R →*₀ S) (graded : PreservesDegree G H q)
    (surj : Function.Surjective q) {n : ℕ} {y : S} (hy : H.Homogeneous n y) :
    ∃ x : R, G.Homogeneous n x ∧ q x = y := by
  by_cases h : y = 0
  · exact ⟨0,G.homogeneous_zero n,(map_zero q).trans h.symm⟩
  obtain ⟨x,rfl⟩ := surj y
  have hx : x ≠ 0 := fun e => h (e ▸ map_zero q)
  have eq : G.degree ⟨x,hx⟩ = n :=
    (graded (x := x) (n := G.degree ⟨x,hx⟩) (fun _ => rfl) h).symm.trans (hy h)
  exact ⟨x,fun _ => eq,rfl⟩

private theorem powers_units (q : R →*₀ S) (f : R) (d : Submonoid.powers f) :
    IsUnit (((awayHom (q f)).comp q) d) := by
  obtain ⟨n,hn⟩ := d.property
  rw [← hn,map_pow]
  exact ((Localization.Away.monoidOf (q f)).map_units ⟨q f,Submonoid.mem_powers _⟩).pow n

/-- Functoriality of ordinary principal localization. -/
noncomputable def principalMap (q : R →*₀ S) (f : R) :
    Localization.Away f →*₀ Localization.Away (q f) :=
  (Localization.Away.monoidOf f).lift₀ ((awayHom (q f)).comp q) (powers_units q f)

@[simp] theorem principalMap_coefficient (q : R →*₀ S) (f x : R) :
    principalMap q f (awayHom f x) = awayHom (q f) (q x) :=
  Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf f) (g := ((awayHom (q f)).comp q).toMonoidHom)
    (powers_units q f) x

/-- The induced homomorphism between the actual degree-zero submonoids. -/
noncomputable def degreeZeroMap (q : R →*₀ S) (graded : PreservesDegree G H q) (f : R) (d : ℕ) :
    G.DegreeZeroChart f d →*₀ H.DegreeZeroChart (q f) d where
  toFun z := ⟨principalMap q f z.val, by
    obtain ⟨n,x,hx,eq⟩ := z.property
    refine ⟨n,q x,graded hx,?_⟩
    simpa only [map_mul,map_pow,principalMap_coefficient] using congrArg (principalMap q f) eq⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' z w := Subtype.ext (map_mul _ _ _)

/-- A graded surjection remains surjective on every degree-zero chart. -/
theorem degreeZeroMap_surjective (q : R →*₀ S) (graded : PreservesDegree G H q)
    (surj : Function.Surjective q) (f : R) (d : ℕ) :
    Function.Surjective (degreeZeroMap G H q graded f d) := by
  intro z
  obtain ⟨n,y,hy,eq⟩ := z.property
  obtain ⟨x,hx,rfl⟩ := exists_homogeneous_preimage G H q graded surj hy
  let frac := (Localization.Away.monoidOf f).mk' x ⟨f^n,⟨n,rfl⟩⟩
  have frac_spec : frac * (awayHom f f)^n = awayHom f x := by
    rw [← map_pow]
    exact (Localization.Away.monoidOf f).mk'_spec x ⟨f^n,⟨n,rfl⟩⟩
  refine ⟨⟨frac,n,x,hx,frac_spec⟩,Subtype.ext ?_⟩
  have hu : IsUnit ((awayHom (q f) (q f))^n) :=
    ((Localization.Away.monoidOf (q f)).map_units ⟨q f,Submonoid.mem_powers _⟩).pow n
  apply hu.isRegular.right
  change principalMap q f frac * (awayHom (q f) (q f)) ^ n = z.val * (awayHom (q f) (q f)) ^ n
  rw [eq]
  simpa only [map_mul,map_pow,principalMap_coefficient] using congrArg (principalMap q f) frac_spec

/-- A graded surjection induces a closed immersion on every projective affine chart. -/
theorem affineMap_degreeZero_isClosedImmersion (q : R →*₀ S) (graded : PreservesDegree G H q)
    (surj : Function.Surjective q) (f : R) (d : ℕ) :
    IsClosedImmersion (affineMap (degreeZeroMap G H q graded f d)) :=
  affineMap_isClosedImmersion _ (degreeZeroMap_surjective G H q graded surj f d)

/-- The local criterion for a graded quotient on a homogeneous projective atlas.
Every target chart is tested on the actual inverse image square. -/
theorem projectiveMap_isClosedImmersion (q : R →*₀ S) (graded : PreservesDegree G H q)
    (surj : Function.Surjective q) {X Y : PointedMonoidScheme.{u}} (m : X ⟶ Y)
    (cover : ∀ y : Y.toSheafedSpace, ∃ (f : R) (d : ℕ)
      (o : affine (G.DegreeZeroChart f d) ⟶ Y) (l : affine (H.DegreeZeroChart (q f) d) ⟶ X),
      SheafedSpace.IsOpenImmersion o.val ∧ y ∈ Set.range o.val.hom.base ∧
      IsPullback l (affineMap (degreeZeroMap G H q graded f d)) m o) : IsClosedImmersion m := by
  apply IsClosedImmersion.of_targetOpenCover
  intro y
  obtain ⟨f,d,o,l,ho,hy,sq⟩ := cover y
  exact ⟨_,_,o,l,_,ho,hy,sq,affineMap_degreeZero_isClosedImmersion G H q graded surj f d⟩

end NagataVerification.MonoidGrading

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u

/-- Surjective chart homomorphisms glue to a closed immersion once their
overlap maps agree and the affine charts are the full inverse images. The
index set may contain repeated charts. -/
theorem exists_closedImmersion_of_affine_quotient_cover {X Y : PointedMonoidScheme.{u}} {ι : Type u}
    {A B : ι → PointedCommMonCat.{u}} (a : ∀ i, affine (A i) ⟶ Y) (b : ∀ i, affine (B i) ⟶ X)
    [∀ i, SheafedSpace.IsOpenImmersion (a i).val] [∀ i, SheafedSpace.IsOpenImmersion (b i).val]
    (coverA : ∀ y : Y.toSheafedSpace, ∃ i, y ∈ Set.range (a i).val.hom.base)
    (coverB : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (b i).val.hom.base)
    (q : ∀ i, A i →*₀ B i) (surj : ∀ i, Function.Surjective (q i))
    (overlap : ∀ i j, ∃ (W : PointedMonoidScheme.{u}) (l : W ⟶ affine (B i)) (r : W ⟶ affine (B j)),
      IsPullback l r (b i) (b j) ∧ l ≫ affineMap (q i) ≫ a i = r ≫ affineMap (q j) ≫ a j)
    (inverseImage : ∀ i j,
      (affineMap (q i) ≫ a i).val.hom.base ⁻¹' Set.range (a j).val.hom.base =
        (b i).val.hom.base ⁻¹' Set.range (b j).val.hom.base) :
    ∃ m : X ⟶ Y, IsClosedImmersion m ∧ ∀ i, IsPullback (b i) (affineMap (q i)) m (a i) := by
  let g := fun i => affineMap (q i) ≫ a i
  obtain ⟨m,fac,_⟩ := existsUnique_openCover_desc b coverB g (by
    intro i j
    obtain ⟨W,l,r,sq,hw⟩ := overlap i j
    obtain ⟨d,dl,dr⟩ := sq.exists_lift _ _ (openBaseChange_isPullback (b i) (b j)).w
    rw [← dl,← dr,Category.assoc,Category.assoc]
    exact congrArg (d ≫ ·) hw)
  have square (j : ι) : IsPullback (b j) (affineMap (q j)) m (a j) := by
    apply isPullback_of_open_range (fac j)
    ext x
    obtain ⟨i,z,rfl⟩ := coverB x
    change z ∈ (b i).val.hom.base ⁻¹' Set.range (b j).val.hom.base ↔
      (b i ≫ m).val.hom.base z ∈ Set.range (a j).val.hom.base
    rw [fac i,← inverseImage i j]
    rfl
  refine ⟨m,IsClosedImmersion.of_targetOpenCover (fun y => ?_),square⟩
  obtain ⟨i,hi⟩ := coverA y
  exact ⟨_,_,a i,b i,affineMap (q i),inferInstance,hi,square i,affineMap_isClosedImmersion _ (surj i)⟩

end NagataVerification.PointedMonoidScheme
