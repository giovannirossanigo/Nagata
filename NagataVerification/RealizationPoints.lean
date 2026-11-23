import NagataVerification.RealizationOpen
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Local-ring points of a realization

A map from the spectrum of a local ring factors through any target open
containing the image of its closed point. This extends the affine monoid-algebra
adjunction to arbitrary pointed monoid schemes.
-/

namespace NagataVerification.Realization

open CategoryTheory Limits AlgebraicGeometry
open PointedMonoidScheme PointedMonoidAlgebra PointedMonoidSpectrum
universe u
variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]
variable {A B : PointedCommMonCat.{u}} {X Y : PointedMonoidScheme.{u}}

/-- The ordinary affine point corresponding to a monoid map into the multiplicative monoid of R. -/
noncomputable def affinePoint (g : A →*₀ R) : Spec (CommRingCat.of R) ⟶ affineScheme k A :=
  Spec.map (CommRingCat.ofHom (lift k g).toRingHom)

theorem affinePoint_over (g : A →*₀ R) :
    affinePoint k R g ≫ affineBase k A = Spec.algebraMap k R := by
  rw [affinePoint, affineBase, Spec.algebraMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (lift k g).commutes))

theorem affinePoint_injective : Function.Injective (affinePoint k R (A := A)) := by
  intro f g e
  have h := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  exact (liftEquiv k (A := A) (R := R)).injective (AlgHom.toRingHom_injective h)

/-- Every ordinary affine algebra point over k is given by a pointed monoid homomorphism. -/
theorem exists_affinePoint (h : Spec (CommRingCat.of R) ⟶ affineScheme k A)
    (hc : h ≫ affineBase k A = Spec.algebraMap k R) :
    ∃ f : A →*₀ R, affinePoint k R f = h := by
  let p := Spec.preimage h
  have e : CommRingCat.ofHom (algebraMap k (PointedMonoidAlgebra k A)) ≫ p =
      CommRingCat.ofHom (algebraMap k R) := by
    apply Spec.map_injective
    exact (Spec.map_comp _ _).trans (by simpa [p] using hc)
  let alg : PointedMonoidAlgebra k A →ₐ[k] R :=
    { p.hom with commutes' := fun c => congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of R => h c) e }
  let g := (liftEquiv k (A := A) (R := R)).symm alg
  have eq : lift k g = alg := (liftEquiv k (A := A) (R := R)).apply_symm_apply alg
  rw [← Spec.map_preimage h]
  exact ⟨g, congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom eq))⟩

/-- The counit at R induces Spec R → Spec k[R]. -/
noncomputable abbrev evaluation :
    Spec (CommRingCat.of R) ⟶ affineScheme k (.of R) :=
  affinePoint k R (A := .of R) (MonoidWithZeroHom.id R)

theorem evaluation_aff (g : A →*₀ R) :
    evaluation k R ≫ aff k (A := .of R) (B := A) (affineMap g) = affinePoint k R g := by
  rw [aff_affineMap, evaluation, affinePoint, affinePoint, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  have he : (lift k (MonoidWithZeroHom.id R)).comp (PointedMonoidAlgebra.map k g) =
      lift k g := by
    apply hom_ext
    intro a
    simp
  exact congrArg AlgHom.toRingHom he

/-- Points over the coefficient ring in the categorical sense. -/
abbrev RingPoint (X : PointedMonoidScheme.{u}) :=
  {g : Spec (CommRingCat.of R) ⟶ realize k X // g ≫ base k X = Spec.algebraMap k R}

variable [IsLocalRing R]

noncomputable def localPoint (g : affine R ⟶ X) : RingPoint k R X :=
  ⟨evaluation k R ≫ fromAffine k (A := .of R) g, by
    obtain ⟨j,h,he⟩ := exists_chart_factor (A := .of R) g
    rw [fromAffine_eq k _ _ h he, Category.assoc, Category.assoc, base_chart, aff_over]
    exact affinePoint_over k R _⟩

theorem localPoint_chart (i : Chart X) (g : i.alg →*₀ R) :
    (localPoint k R (affineMap g ≫ i.ι)).val = affinePoint k R g ≫ chartι k i := by
  change evaluation k R ≫ fromAffine k (A := .of R) (affineMap g ≫ i.ι) = _
  rw [fromAffine_eq k _ i _ rfl, ← Category.assoc, evaluation_aff]

private theorem evaluation_closedPoint :
    center k (evaluation k R (IsLocalRing.closedPoint R)) = maximalPoint := by
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro r
  change lift k (MonoidWithZeroHom.id R) (monomial k R r) ∈ IsLocalRing.maximalIdeal R ↔ ¬ IsUnit r
  rw [lift_monomial]
  rfl

theorem localPoint_closedPoint (g : affine R ⟶ X) :
    support k ((localPoint k R g).val (IsLocalRing.closedPoint R)) =
      g.val.hom.base maximalPoint := by
  obtain ⟨i,h,eh⟩ := exists_chart_factor (A := .of R) g
  change support k ((evaluation k R ≫ fromAffine k (A := .of R) g) _) = _
  rw [fromAffine_eq k _ i h eh]
  change support k (chartι k i (aff k h (evaluation k R _))) = _
  rw [support_chart, center_naturality, evaluation_closedPoint]
  exact congrArg (fun p : affine R ⟶ X => p.val.hom.base maximalPoint) eh

private theorem exists_ring_chart (g : RingPoint k R X) :
    ∃ (i : Chart X) (h : Spec (CommRingCat.of R) ⟶ affineScheme k i.alg),
      h ≫ chartι k i = g.val := by
  obtain ⟨i,xi,e⟩ := chart_cover k (g.val (IsLocalRing.closedPoint R))
  have hs : Set.range g.val ⊆ Set.range (chartι k i) := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.val.continuous).mem_open
      (chartι k i).isOpenEmbedding.isOpen_range ⟨xi,e⟩
  exact ⟨i, AlgebraicGeometry.IsOpenImmersion.lift (chartι k i) g.val hs,
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hs⟩

/-- The closed-point factorization plus the affine adjunction identifies all
R-valued points of a realization over k. -/
theorem localPoint_bijective : Function.Bijective (localPoint k R (X := X)) := by
  constructor
  · intro f g eq
    have centers : f.val.hom.base maximalPoint = g.val.hom.base maximalPoint :=
      (localPoint_closedPoint k R f).symm.trans <|
        (congrArg (fun h : RingPoint k R X => support k (h.val (IsLocalRing.closedPoint R))) eq).trans
          (localPoint_closedPoint k R g)
    obtain ⟨i,hf,ef⟩ := exists_chart_factor (A := .of R) f
    obtain ⟨hg,eg⟩ := affine_factors_open g i.ι
      ⟨hf.val.hom.base maximalPoint, (congrArg (fun p : affine R ⟶ X => p.val.hom.base maximalPoint) ef).trans centers⟩
    let q := coordinateMap hf.val
    let r := coordinateMap hg.val
    have heq : affineMap q = hf := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ hf.property)
    have her : affineMap r = hg := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ hg.property)
    rw [← heq] at ef
    rw [← her] at eg
    rw [← ef, ← eg] at eq ⊢
    have e := congrArg Subtype.val eq
    rw [localPoint_chart, localPoint_chart] at e
    exact congrArg (fun h => affineMap h ≫ i.ι) ((affinePoint_injective k R) ((cancel_mono (chartι k i)).mp e))
  · intro g
    obtain ⟨i,h,he⟩ := exists_ring_chart k R g
    have hc : h ≫ affineBase k i.alg = Spec.algebraMap k R := by
      rw [← base_chart k i, ← Category.assoc, he, g.property]
    obtain ⟨f,hf⟩ := exists_affinePoint k R h hc
    exact ⟨affineMap f ≫ i.ι, Subtype.ext ((localPoint_chart k R i f).trans ((congrArg (· ≫ chartι k i) hf).trans he))⟩

noncomputable def localPointEquiv (X : PointedMonoidScheme.{u}) :
    (affine R ⟶ X) ≃ RingPoint k R X :=
  Equiv.ofBijective _ (localPoint_bijective k R)

theorem localPoint_naturality (p : affine R ⟶ X) (f : X ⟶ Y) :
    (localPoint k R (p ≫ f)).val = (localPoint k R p).val ≫ realizeMap k f := by
  change evaluation k R ≫ fromAffine k (A := .of R) (p ≫ f) = (_ ≫ _) ≫ _
  rw [Category.assoc, fromAffine_comp]

theorem localPoint_naturality_ring (S : Type u) [CommRing S] [Algebra k S] [IsLocalRing S]
    (l : R →ₐ[k] S) (p : affine R ⟶ X) :
    (localPoint k S (affineMap l.toRingHom.toMonoidWithZeroHom ≫ p)).val =
      Spec.map (CommRingCat.ofHom l.toRingHom) ≫ (localPoint k R p).val := by
  obtain ⟨i,h,he⟩ := exists_chart_factor (A := .of R) p
  let q := coordinateMap h.val
  have hq : affineMap q = h := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ h.property)
  rw [← hq] at he
  rw [← he, ← Category.assoc]
  let u := l.toRingHom.toMonoidWithZeroHom
  have comp : affineMap (u.comp q) = affineMap u ≫ affineMap q :=
    Subtype.ext (affineSheafedSpaceMap_comp q u)
  rw [← comp, localPoint_chart, localPoint_chart, ← Category.assoc]
  apply congrArg (· ≫ chartι k i)
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  have eq : lift k (u.comp q) = l.comp (lift k q) := by
    apply hom_ext
    intro a
    simp [u]
  exact congrArg AlgHom.toRingHom eq

end NagataVerification.Realization
