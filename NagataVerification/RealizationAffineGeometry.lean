import NagataVerification.Proposition2_17
import NagataVerification.Lemma2_12
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-! # Realization of affine charts

Primes of the contracted algebra contract to prime ideals of the pointed monoid.
For an open immersion from an affine chart, the realized open is exactly the
inverse image, under this contraction, of the original open.
-/

namespace NagataVerification.Realization

open CategoryTheory Opposite AlgebraicGeometry PointedMonoidScheme
open PointedMonoidAlgebra PointedMonoidSpectrum
universe u
variable (k : Type u) [CommRing k]
variable {A B C : PointedCommMonCat.{u}}

/-- The ordinary affine scheme associated to a pointed monoid. -/
noncomputable abbrev affineScheme (A : PointedCommMonCat.{u}) :=
  Spec (CommRingCat.of (PointedMonoidAlgebra k A))

/-- Affine realization on the opposite category of pointed commutative monoids. -/
noncomputable def affineFunctor : PointedCommMonCat.{u}ᵒᵖ ⥤ Scheme.{u} :=
  (PointedMonoidAlgebra.functor k ⋙ forget₂ (CommAlgCat k) CommRingCat).op ⋙ Scheme.Spec

/-- Realize a geometric morphism between affine pointed monoid schemes. -/
noncomputable def aff (h : affine A ⟶ affine B) : affineScheme k A ⟶ affineScheme k B :=
  (affineFunctor k).map (spectrumFunctorFullyFaithful.preimage (X := op A) (Y := op B) h)

theorem aff_comp (f : affine A ⟶ affine B) (g : affine B ⟶ affine C) :
    aff k (f ≫ g) = aff k f ≫ aff k g := by
  exact (congrArg (fun h => (affineFunctor k).map h)
    (spectrumFunctorFullyFaithful.preimage_comp (X := op A) (Y := op B) (Z := op C) f g)).trans
    ((affineFunctor k).map_comp _ _)

theorem aff_id (A : PointedCommMonCat.{u}) : aff k (𝟙 (affine A)) = 𝟙 (affineScheme k A) := by
  exact (congrArg (fun h => (affineFunctor k).map h)
    (spectrumFunctorFullyFaithful.preimage_id (X := op A))).trans ((affineFunctor k).map_id _)

theorem aff_affineMap (f : B →*₀ A) :
    aff k (affineMap f) = Spec.map (CommRingCat.ofHom (map k f).toRingHom) := by
  change (affineFunctor k).map
    (spectrumFunctorFullyFaithful.preimage (spectrumFunctor.map (Quiver.Hom.op (show B ⟶ A from f)))) = _
  rw [spectrumFunctorFullyFaithful.preimage_map]
  rfl

/-- Realization of an isomorphism between affine monoid schemes. -/
noncomputable def affIso (e : affine A ≅ affine B) : affineScheme k A ≅ affineScheme k B where
  hom := aff k e.hom
  inv := aff k e.inv
  hom_inv_id := by rw [← aff_comp, e.hom_inv_id, aff_id]
  inv_hom_id := by rw [← aff_comp, e.inv_hom_id, aff_id]

/-- Contraction along the universal pointed monomial. -/
noncomputable def center (x : affineScheme k A) : PointedMonoidSpectrum A where
  asIdeal := {
    carrier := {a | monomial k A a ∈ x.asIdeal}
    smul_mem' := fun c a ha => by
      change monomial k A (c * a) ∈ x.asIdeal
      rw [map_mul]
      exact x.asIdeal.mul_mem_left _ ha }
  zero_mem := by change monomial k A 0 ∈ x.asIdeal; rw [map_zero]; exact x.asIdeal.zero_mem
  one_notMem := by change monomial k A 1 ∉ x.asIdeal; rw [map_one]; exact x.isPrime.one_notMem
  prime a b h := by
    change monomial k A (a*b) ∈ x.asIdeal at h
    rw [map_mul] at h
    exact x.isPrime.mem_or_mem h

theorem center_naturality (f : affine A ⟶ affine B) (x : affineScheme k A) :
    center k (aff k f x) = f.val.hom.base (center k x) := by
  let h := coordinateMap f.val
  have eh : affineMap h = f := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ f.property)
  rw [← eh, aff_affineMap]
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro b
  change map k h (monomial k B b) ∈ x.asIdeal ↔ monomial k A (h b) ∈ x.asIdeal
  rw [map_monomial]

private theorem iso_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : Function.Surjective f := by
  intro y
  exact ⟨inv f y, congrArg (fun g => (g : Y ⟶ Y) y) (IsIso.inv_hom_id f)⟩

/-- On the standard principal chart, realization gives the ordinary principal open. -/
private theorem principal_chart (t : A) :
    let h : A →*₀ Localization.Away t := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)
    let j := affineMap h
    AlgebraicGeometry.IsOpenImmersion (aff k (A := .of (Localization.Away t)) (B := A) j) ∧
      Set.range (aff k (A := .of (Localization.Away t)) (B := A) j) =
        center k ⁻¹' Set.range j.val.hom.base := by
  let L := Localization.Away (monomial k A t)
  let u : CommRingCat.of (PointedMonoidAlgebra k A) ⟶ CommRingCat.of L :=
    CommRingCat.ofHom (algebraMap _ _)
  let e := (awayEquiv k t).toRingEquiv.toCommRingCatIso
  let h : A →*₀ Localization.Away t := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)
  have eq : CommRingCat.ofHom (map k h).toRingHom = u ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have eq' : (awayEquiv k t).toAlgHom.comp (map k h) =
        IsScalarTower.toAlgHom k (PointedMonoidAlgebra k A) L := by
      apply hom_ext
      intro a
      rw [AlgHom.comp_apply, map_monomial]
      exact awayEquiv_monomial k t a
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom eq')
  dsimp only
  rw [aff_affineMap, eq, Spec.map_comp]
  constructor
  · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (Spec.map e.inv ≫ Spec.map u))
  · change Set.range (Spec.map u ∘ Spec.map e.inv) = _
    refine ((iso_surjective (Spec.map e.inv)).range_comp _).trans ?_
    exact (PrimeSpectrum.localization_away_comap_range L (monomial k A t)).trans
      (congrArg (Set.preimage (center k (A := A)))
        (principalLocalization_range t (Localization.Away.monoidOf t))).symm

/-- All affine open immersions realize to ordinary open immersions, with exact
pointwise description of the image by contraction to the pointed monoid. -/
theorem affine_open (f : affine A ⟶ affine B) [SheafedSpace.IsOpenImmersion f.val]
    [Nontrivial A] : AlgebraicGeometry.IsOpenImmersion (aff k f) ∧
      Set.range (aff k f) = center k ⁻¹' Set.range f.val.hom.base := by
  have : Nonempty (affine A).toSheafedSpace := ⟨maximalPoint⟩
  obtain ⟨t,e,he⟩ := affine_open_is_principal (affine A) (isAffine_affine A) f
  let D := PointedCommMonCat.of (Localization.Away t)
  let d : affine A ≅ affine D := e ≪≫ (principalOpenIso t (Localization.Away.monoidOf t)).symm
  let j : affine D ⟶ affine B := affineMap (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t))
  have fac : d.hom ≫ j = f := (Category.assoc _ _ _).trans he
  let d' := affIso k (A := A) (B := D) d
  let j' := aff k (A := D) (B := B) j
  have ef : aff k f = d'.hom ≫ j' :=
    (congrArg (aff k (A := A) (B := B)) fac.symm).trans
      (aff_comp k (A := A) (B := D) (C := B) d.hom j)
  obtain ⟨hj,hr⟩ := principal_chart (A := B) k t
  have : AlgebraicGeometry.IsOpenImmersion j' := hj
  refine ⟨ef.symm ▸ (inferInstance : AlgebraicGeometry.IsOpenImmersion (d'.hom ≫ j')),?_⟩
  have hsur : Function.Surjective d.hom.val.hom.base :=
    fun x => ⟨d.inv.val.hom.base x, congrArg (fun p : affine D ⟶ affine D => p.val.hom.base x) d.inv_hom_id⟩
  have hmono : Set.range j.val.hom.base = Set.range f.val.hom.base :=
    (hsur.range_comp j.val.hom.base).symm.trans
      (congrArg (fun p : affine A ⟶ affine B => Set.range p.val.hom.base) fac)
  have hring : Set.range (aff k f) = Set.range j' :=
    (congrArg (fun p : affineScheme k A ⟶ affineScheme k B => Set.range p) ef).trans
      ((iso_surjective d'.hom).range_comp j')
  exact hring.trans (hr.trans (congrArg (Set.preimage (center k (A := B))) hmono))

end NagataVerification.Realization
