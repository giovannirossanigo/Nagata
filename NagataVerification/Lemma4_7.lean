import NagataVerification.Lemma4_4
import NagataVerification.Definition2_27

set_option linter.style.header false

/-!
# Lemma 4.7 — extension of ideals

Both assertions hold over quasi-compact quasi-separated pointed monoid schemes.
The affine construction clears denominators inside the ambient ideal. One extra
factor of the chart denominator bounds the unit locus, and gluing across a
finite affine cover preserves this bound.
-/

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace PointedMonoidSpectrum
universe u
variable {A : Type u} [CommMonoidWithZero A]

/-- A compact open in an affine pointed monoid scheme is exactly the unit
locus of the associated ideal sheaf of a finite family of coefficients. -/
theorem exists_finite_unitLocus_eq (W : Opens (PointedMonoidSpectrum A))
    (hc : IsCompact W.carrier) :
    ∃ S : Set A, S.Finite ∧ (affineGenerated S).unitLocus = W := by
  classical
  have loc (x : W) : ∃ a : A, x.val ∈ basicOpen a ∧ basicOpen a ⊆ W.carrier := by
    obtain ⟨_, ⟨a, rfl⟩, hx, hs⟩ :=
      principalOpen_basis.exists_subset_of_mem_open x.property W.isOpen
    exact ⟨a, hx, hs⟩
  choose a hmem hsub using loc
  have cov : W.carrier ⊆ ⋃ x, basicOpen (a x) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover _ (fun x => isOpen_basicOpen (a x)) cov
  let S := a '' (t : Set W)
  refine ⟨S, t.finite_toSet.image a, ?_⟩
  apply SetLike.ext
  intro p
  have eq : p ∈ (affineGenerated S).unitLocus ↔ ¬ (S ⊆ p.asIdeal) := by
    have hv : (p ∉ (affineGenerated S).unitLocus) ↔ S ⊆ p.asIdeal :=
      mem_vanishingLocus_affineGenerated S p
    exact ⟨fun hp hs => hv.mpr hs hp, fun hn => by_contra (fun hp => hn (hv.mp hp))⟩
  rw [eq]
  constructor
  · intro h
    by_contra hp
    apply h
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    exact hp (hsub x hn)
  · intro hp h
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hp)
    obtain ⟨hxt, hpx⟩ := Set.mem_iUnion.mp hx
    exact hpx (h ⟨x, hxt, rfl⟩)

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification

open PointedMonoidSpectrum
universe u

section LocalIdeals

variable {A L : Type*} [CommMonoidWithZero A] [CommMonoidWithZero L]

private theorem mem_ideal_of_unit_multiple {M : Type*} [CommMonoidWithZero M]
    (J : SemigroupIdeal M) {z u : M} (hu : IsUnit u) (h : z * u ∈ J) : z ∈ J := by
  obtain ⟨v, rfl⟩ := hu
  simpa only [mul_left_comm v.inv z, v.inv_val, mul_one] using J.mul_mem v.inv h

/-- An element belongs to an extended ideal on a principal open precisely when
a power of the denominator clears it to an element of the original ideal. -/
theorem mem_localizedIdeal_iff (t : A) (f : Submonoid.LocalizationMap.AwayMap t L)
    (K : SemigroupIdeal A) (z : L) :
    z ∈ SemigroupIdeal.closure (f '' (K : Set A)) ↔
      ∃ a ∈ K, ∃ n : ℕ, z * f (t ^ n) = f a := by
  constructor
  · intro hz
    obtain ⟨c, _, ⟨b, hb, rfl⟩, rfl⟩ := SemigroupIdeal.mem_closure''.mp hz
    obtain ⟨d, n, hd⟩ := exists_power_denominator t f c
    refine ⟨d * b, K.mul_mem d hb, n, ?_⟩
    rw [mul_right_comm c, hd, map_mul]
  · rintro ⟨a, ha, n, h⟩
    let J := SemigroupIdeal.closure (f '' (K : Set A))
    have hm : z * f (t ^ n) ∈ J := h.symm ▸ SemigroupIdeal.subset_closure ⟨a, ha, rfl⟩
    have hu : IsUnit (f (t ^ n)) := f.map_units ⟨_, ⟨n, rfl⟩⟩
    exact mem_ideal_of_unit_multiple J hu hm

/-- Contraction from a principal localization is saturation by its denominator.
No cancellation assumption is needed on the coordinate monoid. -/
theorem coefficient_mem_localizedIdeal_iff (t : A) (f : Submonoid.LocalizationMap.AwayMap t L)
    (K : SemigroupIdeal A) (a : A) :
    f a ∈ SemigroupIdeal.closure (f '' (K : Set A)) ↔ ∃ n : ℕ, t ^ n * a ∈ K := by
  rw [mem_localizedIdeal_iff]
  constructor
  · rintro ⟨b, hb, n, eq⟩
    obtain ⟨c, hc⟩ := f.exists_of_eq ((map_mul f a (t ^ n)).trans eq)
    obtain ⟨m, hm⟩ := c.property
    have h : t ^ m * (a * t ^ n) = t ^ m * b := by simpa only [hm] using hc
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_assoc, mul_comm (t ^ n) a, h]
    exact K.mul_mem _ hb
  · rintro ⟨n, hn⟩
    exact ⟨_, hn, n, (mul_comm _ _).trans (map_mul f _ _).symm⟩

end LocalIdeals

end NagataVerification
namespace NagataVerification

open PointedMonoidSpectrum
universe u

/-- Extend compatible finitely generated coordinate ideals on a finite family
of principal opens, within an arbitrary ambient ideal. Compatibility is tested
on each double localization by the membership of restricted coefficients. -/
theorem exists_finite_ideal_extension_on_principal_cover
    {A : Type*} [CommMonoidWithZero A] {ι : Type*} [Finite ι] (t : ι → A)
    {L : ι → Type*} [∀ i, CommMonoidWithZero (L i)]
    (f : ∀ i, Submonoid.LocalizationMap.AwayMap (t i) (L i))
    (K : SemigroupIdeal A) (J : ∀ i, SemigroupIdeal (L i)) (hfg : ∀ i, (J i).FG)
    (hK : ∀ i, J i ≤ SemigroupIdeal.closure (f i '' (K : Set A)))
    (overlap : ∀ i j a, f i a ∈ J i →
      Localization.Away.monoidOf (f j (t i)) (f j a) ∈
        SemigroupIdeal.closure (Localization.Away.monoidOf (f j (t i)) '' (J j : Set (L j)))) :
    ∃ S : Set A, S.Finite ∧ S ⊆ K ∧ (∀ i, SemigroupIdeal.closure (f i '' S) = J i) ∧
      ∀ a ∈ S, ∃ i, t i ∣ a := by
  classical
  let := Fintype.ofFinite ι
  have clear (i : ι) (z : L i) (hz : z ∈ J i) :
      ∃ a ∈ K, (∀ j, f j a ∈ J j) ∧ ∃ n : ℕ, z * f i (t i ^ n) = f i a := by
    obtain ⟨a, ha, n, eq⟩ := (mem_localizedIdeal_iff _ _ _ _).mp (hK i hz)
    have hi : f i a ∈ J i := by
      rw [← eq, mul_comm]
      exact (J i).mul_mem _ hz
    have single (j : ι) : ∃ m : ℕ, (f j (t i)) ^ m * f j a ∈ J j :=
      (coefficient_mem_localizedIdeal_iff _ _ _ _).mp (overlap i j a hi)
    choose m hm using single
    let N := Finset.univ.sup m
    refine ⟨t i ^ N * a, K.mul_mem _ ha, ?_, n + N, ?_⟩
    · intro j
      have le : m j ≤ N := Finset.le_sup (Finset.mem_univ j)
      have eq' : (f j (t i)) ^ N * f j a =
          (f j (t i)) ^ (N - m j) * ((f j (t i)) ^ m j * f j a) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel le]
      rw [map_mul, map_pow, eq']
      exact (J j).mul_mem _ (hm j)
    · rw [pow_add, map_mul, ← mul_assoc, eq, map_mul, mul_comm]
  choose T hT eT using hfg
  let (i : ι) : Finite (T i) := (hT i).to_subtype
  have lift (p : Σ i, T i) := clear p.1 p.2.val
    (eT p.1 ▸ SemigroupIdeal.subset_closure p.2.property)
  choose a ha hall n hn using lift
  let b (p : Σ i, T i) := t p.1 * a p
  refine ⟨Set.range b, Set.finite_range b, Set.range_subset_iff.mpr
    (fun p => K.mul_mem _ (ha p)), ?_, ?_⟩
  swap
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.1, a p, rfl⟩
  intro i
  apply le_antisymm
  · apply SemigroupIdeal.closure_le.mpr
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    change f i (t p.1 * a p) ∈ J i
    rw [map_mul]
    exact (J i).mul_mem _ (hall p i)
  · rw [eT i]
    apply SemigroupIdeal.closure_le.mpr
    intro z hz
    let p : Σ j, T j := ⟨i, z, hz⟩
    have he : z * f i (t i ^ (n p + 1)) = f i (b p) := by
      change z * f i (t i ^ (n p + 1)) = f i (t i * a p)
      rw [pow_succ, map_mul, ← mul_assoc, hn p, mul_comm, map_mul]
    apply mem_ideal_of_unit_multiple _ ((f i).map_units ⟨_, ⟨n p + 1, rfl⟩⟩)
    exact he.symm ▸ SemigroupIdeal.subset_closure ⟨_, ⟨p, rfl⟩, rfl⟩

end NagataVerification

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace Opposite PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}}

private theorem overlap_coefficient {A : Type u} [CommMonoidWithZero A]
    {W : PointedMonoidScheme.{u}} (o : W ⟶ affine A) [Mono o]
    (J : IdealSheaf W) (s t : A)
    (i : affine (Localization.Away s) ⟶ W) (j : affine (Localization.Away t) ⟶ W)
    (hi : i ≫ o = affineMap (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf s)))
    (hj : j ≫ o = affineMap (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)))
    (P : Set (Localization.Away s)) (Q : Set (Localization.Away t))
    (hP : J.extend i = affineGenerated P) (hQ : J.extend j = affineGenerated Q)
    (a : A) (ha : Localization.Away.monoidOf s a ∈ coordinateIdeal P) :
    let f := Localization.Away.monoidOf t
    let g := Localization.Away.monoidOf (f s)
    g (f a) ∈ SemigroupIdeal.closure (g '' (coordinateIdeal Q : Set _)) := by
  let f := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)
  let d := Localization.Away.monoidOf (f s)
  let g := MonoidWithZeroHom.ofClass d
  let k := localizeHom f s (Localization.Away.monoidOf s) d
  have alg : k.comp (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf s)) = g.comp f := by
    ext a
    exact localizeHom_apply f s (Localization.Away.monoidOf s) d a
  have fac : affineMap k ≫ i = affineMap g ≫ j := by
    apply (cancel_mono o).mp
    rw [Category.assoc, Category.assoc, hi, hj]
    apply Subtype.ext
    change affineSheafedSpaceMap k ≫ affineSheafedSpaceMap
      (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf s)) =
      affineSheafedSpaceMap g ≫ affineSheafedSpaceMap f
    rw [← affineSheafedSpaceMap_comp, ← affineSheafedSpaceMap_comp]
    exact congrArg affineSheafedSpaceMap alg
  have he : affineGenerated (k '' P) = affineGenerated (g '' Q) := by
    rw [← affineGenerated_extend, ← affineGenerated_extend, ← hP, ← hQ, ← extend_comp,
      ← extend_comp, fac]
  have hc := (affineGenerated_eq_iff _ _).mp he
  change coordinateIdeal (k '' P) = coordinateIdeal (g '' Q) at hc
  rw [coordinateIdeal_image, coordinateIdeal_image] at hc
  change g (f a) ∈ SemigroupIdeal.closure (g '' (coordinateIdeal Q : Set _))
  rw [← hc]
  exact SemigroupIdeal.subset_closure ⟨_, ha, localizeHom_apply f s _ d a⟩

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u

/-- Affine-base case of Lemma 4.7. A finitely generated ideal on a quasi-compact
open extends inside the prescribed ambient quasi-coherent ideal. -/
theorem exists_finite_extension_affine {A : Type u} [CommMonoidWithZero A]
    {W : PointedMonoidScheme.{u}} (o : W ⟶ affine A) [ho : SheafedSpace.IsOpenImmersion o.val]
    (hc : IsCompact (Set.range o.val.hom.base)) (T : Set A) (J : IdealSheaf W)
    (hfg : J.HasFiniteAffinePresentations) (hJ : J ≤ (affineGenerated T).extend o) :
    ∃ S : Set A, S.Finite ∧ affineGenerated S ≤ affineGenerated T ∧
      (affineGenerated S).extend o = J ∧ (affineGenerated S).unitLocus.carrier ⊆
        Set.range o.val.hom.base := by
  classical
  let U : Opens (PointedMonoidSpectrum A) := ⟨Set.range o.val.hom.base, ho.base_open.isOpen_range⟩
  obtain ⟨D, hD, hDU⟩ := exists_finite_unitLocus_eq U hc
  let _ : Finite D := hD.to_subtype
  have hcov (p : PointedMonoidSpectrum A) : p ∈ U ↔ ∃ i : D, p ∈ basicOpen i.val := by
    have h : (p ∉ U) ↔ D ⊆ p.asIdeal := by
      rw [← hDU]
      exact mem_vanishingLocus_affineGenerated D p
    constructor
    · intro hp
      by_contra! hn
      exact h.mpr (fun a ha => by
        have := hn (⟨a, ha⟩ : D)
        simpa [basicOpen] using this) hp
    · rintro ⟨i, hi⟩
      by_contra hn
      exact hi (h.mp hn i.property)
  let f (i : D) := Localization.Away.monoidOf i.val
  let q (i : D) := affineMap (MonoidWithZeroHom.ofClass (f i))
  have hr (i : D) : Set.range (q i).val.hom.base = basicOpen i.val :=
    principalLocalization_range i.val (f i)
  have hf (i : D) : SheafedSpace.IsOpenImmersion (q i).val :=
    principalLocalization_isOpenImmersion i.val (f i)
  have chart (i : D) : ∃ j : affine (Localization.Away i.val) ⟶ W,
      SheafedSpace.IsOpenImmersion j.val ∧ j ≫ o = q i := by
    have inc : Set.range (q i).val.hom.base ⊆ Set.range o.val.hom.base := by
      rw [hr]
      exact fun x hx => (hcov x).mpr ⟨i, hx⟩
    let l := PointedMonoidSheafedSpace.openImmersionLift o.val (q i).val inc
    have eq : l ≫ o.val = (q i).val := PointedMonoidSheafedSpace.openImmersionLift_fac _ _ _
    exact ⟨⟨l, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (eq ▸ (q i).property)⟩,
      PointedMonoidSheafedSpace.openImmersionLift_isOpenImmersion _ _ _, Subtype.ext eq⟩
  choose j hj fac using chart
  have cover (x : W.toSheafedSpace) : ∃ i, x ∈ Set.range (j i).val.hom.base := by
    obtain ⟨i, hi⟩ := (hcov (o.val.hom.base x)).mp ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (hr i).symm ▸ hi
    refine ⟨i, y, ho.base_open.injective ?_⟩
    exact (congrArg (fun m => (m : affine (Localization.Away i.val) ⟶ affine A).val.hom.base y)
      (fac i)).trans hy
  have pres (i : D) := (hasFiniteAffinePresentations_iff_onAffineOpens J).mp hfg
    (PointedCommMonCat.of (Localization.Away i.val)) (j i) (hj i)
  choose P hP eP using pres
  have hfin (i : D) : (coordinateIdeal (P i)).FG :=
    ⟨insert 0 (P i), (hP i).insert _, rfl⟩
  have bound (i : D) : coordinateIdeal (P i) ≤
      SemigroupIdeal.closure (f i '' (coordinateIdeal T : Set A)) := by
    have h := extend_mono hJ (j i)
    rw [eP, ← extend_comp, fac, affineGenerated_extend] at h
    have h' := (affineGenerated_le_iff_coordinate _ _).mp h
    rwa [coordinateIdeal_image] at h'
  obtain ⟨S, hS, hSK, hloc, hdiv⟩ := exists_finite_ideal_extension_on_principal_cover
    (fun i : D => i.val) f (coordinateIdeal T) (fun i => coordinateIdeal (P i)) hfin bound
    (fun i k => overlap_coefficient o J i.val k.val (j i) (j k) (fac i) (fac k)
      (P i) (P k) (eP i) (eP k))
  refine ⟨S, hS, (affineGenerated_le_iff_coordinate ..).mpr ?_, ?_, ?_⟩
  · exact SemigroupIdeal.closure_le.mpr
      (Set.insert_subset (SemigroupIdeal.subset_closure (Set.mem_insert _ _)) hSK)
  · apply ext_of_openImmersion_cover j hj cover
    intro i
    rw [← extend_comp, fac, affineGenerated_extend, eP]
    apply (affineGenerated_eq_iff ..).mpr
    change coordinateIdeal (f i '' S) = coordinateIdeal (P i)
    apply le_antisymm
    · apply SemigroupIdeal.closure_le.mpr
      exact Set.insert_subset (SemigroupIdeal.subset_closure (Set.mem_insert _ _))
        ((hloc i) ▸ SemigroupIdeal.subset_closure)
    · rw [← hloc i]
      exact SemigroupIdeal.closure_mono (Set.subset_insert _ _)
  · intro p hp
    by_contra hn
    have hv : p ∈ (affineGenerated S).vanishingLocus := by
      apply (mem_vanishingLocus_affineGenerated S p).mpr
      intro a ha
      obtain ⟨i, d, rfl⟩ := hdiv a ha
      have hi : i.val ∈ p.asIdeal := by
        by_contra h
        exact hn ((hcov p).mpr ⟨i,h⟩)
      change i.val * d ∈ p.asIdeal
      rw [mul_comm]
      exact p.asIdeal.mul_mem d hi
    exact hv hp

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory Opposite TopologicalSpace PointedMonoidSpectrum AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}}

theorem unitIdeal_hasFiniteAffinePresentations :
    (unitIdeal X).HasFiniteAffinePresentations := by
  apply (hasFiniteAffinePresentations_iff_onAffineOpens _).mpr
  intro A j _
  exact ⟨{1}, Set.finite_singleton _, unitIdeal_extend_affine j⟩

theorem HasFiniteAffinePresentations.isQuasiCoherent {I : IdealSheaf X}
    (h : I.HasFiniteAffinePresentations) : I.IsQuasiCoherent := by
  intro A j hj
  obtain ⟨S, _, hS⟩ := (hasFiniteAffinePresentations_iff_onAffineOpens _).mp h A j hj
  exact ⟨S,hS⟩

end NagataVerification.PointedMonoidScheme.IdealSheaf
namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

private def FiniteOn (I : IdealSheaf X) (U : Opens X.toSheafedSpace) : Prop :=
  ∀ (A : PointedCommMonCat.{u}) (j : affine A ⟶ X), SheafedSpace.IsOpenImmersion j.val →
    Set.range j.val.hom.base ⊆ U → ∃ S : Set A, S.Finite ∧ I.extend j = affineGenerated S

private theorem finiteOn_of_restrict_eq {I H : IdealSheaf X} {U : Opens X.toSheafedSpace}
    (eq : H.restrict U = I.restrict U) (hI : FiniteOn I U) : FiniteOn H U := by
  intro A j hj hr
  rw [extend_eq_of_restrict U eq j hr]
  exact hI A j hj hr

private theorem finiteOn_of_chart {B : PointedCommMonCat.{u}} (j : affine B ⟶ X)
    [hj : SheafedSpace.IsOpenImmersion j.val] (I : IdealSheaf X)
    {T : Set B} (hf : T.Finite) (eq : I.extend j = affineGenerated T) :
    FiniteOn I ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩ := by
  intro A o _ hr
  obtain ⟨r, rfl⟩ := factor_through_open j o hr
  let k := coordinateMap r.val
  have hk : affineMap k = r := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ r.property)
  refine ⟨k '' T, hf.image k, ?_⟩
  rw [extend_comp, eq, ← hk, affineGenerated_extend]

private theorem finiteOn_of_finite_open {U : Opens X.toSheafedSpace} (I : IdealSheaf X)
    (h : (I.restrict U).HasFiniteAffinePresentations) : FiniteOn I U := by
  intro A j hj hr
  obtain ⟨r, hr', fac⟩ := IsOpenImmersion.factor_through (j := X.ofRestrict U) (f := j)
    (fun x hx => ⟨⟨x, hr hx⟩, rfl⟩)
  rw [← fac, extend_comp, extend_ofRestrict]
  exact (hasFiniteAffinePresentations_iff_onAffineOpens _).mp h A r hr'

private theorem finite_extend_of_finiteOn {U : Opens X.toSheafedSpace} (I : IdealSheaf X)
    (h : FiniteOn I U) (j : Y ⟶ X) [hj : SheafedSpace.IsOpenImmersion j.val]
    (hr : Set.range j.val.hom.base ⊆ U) : (I.extend j).HasFiniteAffinePresentations := by
  apply (hasFiniteAffinePresentations_iff_onAffineOpens _).mpr
  intro A a ha
  rw [← extend_comp]
  exact h A (a ≫ j) (inferInstanceAs (SheafedSpace.IsOpenImmersion (a.val ≫ j.val)))
    (by rintro _ ⟨x, rfl⟩; exact hr ⟨a.val.hom.base x, rfl⟩)

private theorem finiteOn_sup {I : IdealSheaf X} {U V : Opens X.toSheafedSpace}
    (hU : FiniteOn I U) (hV : FiniteOn I V) : FiniteOn I (U ⊔ V) := by
  intro A j hj hr
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    exact hU A j hj (by rintro _ ⟨p, rfl⟩; exact ((spectrum_isEmpty_of_subsingleton (A := A)).false p).elim)
  | inr _ =>
    have incl (W : Opens X.toSheafedSpace) (hp : j.val.hom.base maximalPoint ∈ W) :
        Set.range j.val.hom.base ⊆ W := by
      have eq := open_eq_univ_of_mem_maximalPoint (j.val.hom.base ⁻¹' W.carrier)
        (W.isOpen.preimage j.val.hom.base.hom.continuous) hp
      rintro _ ⟨p, rfl⟩
      exact Set.eq_univ_iff_forall.mp eq p
    exact (hr ⟨maximalPoint, rfl⟩).elim (fun hp => hU A j hj (incl U hp))
      (fun hp => hV A j hj (incl V hp))

private theorem restrict_eq_on_smaller {I J : IdealSheaf X} {U V : Opens X.toSheafedSpace}
    (h : I.restrict U = J.restrict U) (sub : V ≤ U) : I.restrict V = J.restrict V := by
  rw [← extend_ofRestrict, ← extend_ofRestrict]
  exact extend_eq_of_restrict U h _ (by rintro _ ⟨x, rfl⟩; exact sub x.property)

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X : PointedMonoidScheme.{u}}

private theorem extend_over_affine_chart (hX : IsQuasiSeparatedScheme X)
    (K H : IdealSheaf X) (hK : K.IsQuasiCoherent) (hHK : H ≤ K)
    (U : Opens X.toSheafedSpace) (hU : IsCompact U.carrier) (hfin : FiniteOn H U)
    (B : PointedCommMonCat.{u}) (j : affine B ⟶ X) (hj : SheafedSpace.IsOpenImmersion j.val) :
    let V : Opens X.toSheafedSpace := ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩
    ∃ L : IdealSheaf X, L ≤ K ∧ L.restrict U = H.restrict U ∧ FiniteOn L (U ⊔ V) ∧
      ∀ x ∈ V, x ∈ L.unitLocus → x ∈ U := by
  let V : Opens X.toSheafedSpace := ⟨Set.range j.val.hom.base, hj.base_open.isOpen_range⟩
  let D := (Opens.map j.val.hom.base).obj U
  let a := (affine B).ofRestrict D
  have ha : SheafedSpace.IsOpenImmersion a.val := ofRestrict_isOpenImmersion _ _
  have haj : SheafedSpace.IsOpenImmersion (a ≫ j).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (a.val ≫ j.val))
  have hrD : Set.range a.val.hom.base = D.carrier := Subtype.range_coe
  have hr : Set.range (a ≫ j).val.hom.base = (U ⊓ V).carrier := by
    change Set.range (j.val.hom.base ∘ a.val.hom.base) = U.carrier ∩ Set.range j.val.hom.base
    rw [Set.range_comp, hrD, ← Set.image_preimage_eq_inter_range]
    rfl
  have cD : IsCompact (Set.range a.val.hom.base) := by
    rw [hrD, hj.base_open.isEmbedding.isCompact_iff]
    change IsCompact (j.val.hom.base '' (j.val.hom.base ⁻¹' U.carrier))
    rw [Set.image_preimage_eq_inter_range]
    exact hX.isCompact_inter U.isOpen hU V.isOpen (isCompact_range_affine j)
  obtain ⟨T, hT⟩ := hK _ j hj
  have hFD : ((H.extend j).extend a).HasFiniteAffinePresentations := by
    rw [← extend_comp]
    apply finite_extend_of_finiteOn H hfin
    exact hr ▸ (show (U ⊓ V).carrier ⊆ U.carrier from inf_le_left)
  have hKD : (H.extend j).extend a ≤ (affineGenerated T).extend a :=
    hT ▸ extend_mono (extend_mono hHK j) a
  obtain ⟨S, hS, hST, he, support⟩ := exists_finite_extension_affine a cD T _ hFD hKD
  let G := (affineGenerated S).contract j
  have ge : G.extend j = affineGenerated S := extend_contract_open j _
  have hcomp : H.restrict (U ⊓ V) = G.restrict (U ⊓ V) := by
    apply restrict_eq_of_extend (a ≫ j)
    · rw [extend_comp, extend_comp, ge, he]
    · exact hr.ge
  obtain ⟨M, mU, mV⟩ := glue_two_restrictions H G U V hcomp
  have onU : (infIdeal M K).restrict U = H.restrict U :=
    (restrict_infIdeal_of_le M K U (mU ▸ (show H.restrict U ≤ K.restrict U from
      fun w => hHK ((Opens.isOpenEmbedding U).functor.obj w)))).trans mU
  have GK : G.restrict V ≤ K.restrict V := restrict_le_of_extend j
    (ge ▸ hT ▸ hST) V (fun _ h => h)
  have onV : (infIdeal M K).restrict V = G.restrict V :=
    (restrict_infIdeal_of_le M K V (mV ▸ GK)).trans mV
  refine ⟨infIdeal M K, infIdeal_le_right _ _, onU,
    finiteOn_sup (finiteOn_of_restrict_eq onU hfin)
      (finiteOn_of_restrict_eq onV (finiteOn_of_chart j G hS ge)), ?_⟩
  rintro _ ⟨y,rfl⟩ hy
  have h := mem_unitLocus_extend (infIdeal M K) j y hy
  rw [extend_eq_of_restrict V onV j (fun _ h => h), ge] at h
  have hyD : y ∈ D.carrier := hrD ▸ support h
  exact hyD

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X : PointedMonoidScheme.{u}}

/-- The prescribed-ideal assertion of Lemma 4.7 on an arbitrary quasi-compact
quasi-separated pointed monoid scheme. The finite extension is contained
in the given quasi-coherent ambient ideal. -/
theorem exists_extension_of_quasiCompact_open (compact : IsQuasiCompactScheme X)
    (qs : IsQuasiSeparatedScheme X) (W : Opens X.toSheafedSpace) (cw : IsCompact W.carrier)
    (K : IdealSheaf X) (hK : K.IsQuasiCoherent) (J : IdealSheaf (X.restrict W))
    (hf : J.HasFiniteAffinePresentations) (hJ : J ≤ K.restrict W) :
    ∃ H : IdealSheaf X, H ≤ K ∧ H.HasFiniteAffinePresentations ∧ H.restrict W = J ∧ H.unitLocus ≤ W := by
  classical
  obtain ⟨A, j, t, hj, cov⟩ := exists_finite_affine_cover Set.univ isOpen_univ compact
  let V (i : (Set.univ : Set X.toSheafedSpace)) : Opens X.toSheafedSpace :=
    ⟨Set.range (j i).val.hom.base, (hj i).base_open.isOpen_range⟩
  have build (s : Finset (Set.univ : Set X.toSheafedSpace)) :
      ∃ U : Opens X.toSheafedSpace, IsCompact U.carrier ∧ W ≤ U ∧ (∀ i ∈ s, V i ≤ U) ∧
        ∃ H : IdealSheaf X, H ≤ K ∧ H.restrict W = J ∧ FiniteOn H U ∧
          (∀ x ∈ U, x ∈ H.unitLocus → x ∈ W) := by
    induction s using Finset.induction_on with
    | empty =>
      let F := J.contract (X.ofRestrict W)
      have e : F.restrict W = J := restrict_contract_ofRestrict W J
      have l : F.restrict W ≤ K.restrict W := e ▸ hJ
      have eq : (infIdeal F K).restrict W = J := (restrict_infIdeal_of_le _ _ _ l).trans e
      exact ⟨W, cw, le_rfl, by simp, infIdeal F K, infIdeal_le_right _ _, eq,
        finiteOn_of_finite_open _ (eq ▸ hf), fun _ hx _ => hx⟩
    | insert i s _ ih =>
      obtain ⟨U, cU, wU, covered, H, HK, hw, hfin, supp⟩ := ih
      obtain ⟨L, LK, onU, fin, supV⟩ := extend_over_affine_chart qs K H hK HK U cU hfin _ (j i) (hj i)
      refine ⟨U ⊔ V i, cU.union (isCompact_range_affine (j i)), wU.trans le_sup_left, ?_,
        L, LK, (restrict_eq_on_smaller onU wU).trans hw, fin, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact le_sup_right
        · exact (covered k hk).trans le_sup_left
      · intro x hx hunit
        have hu : x ∈ U := hx.elim id (fun hv => supV x hv hunit)
        have loc := (mem_unitLocus_restrict_iff L U ⟨x,hu⟩).mpr hunit
        rw [onU] at loc
        exact supp x hu ((mem_unitLocus_restrict_iff H U ⟨x,hu⟩).mp loc)
  obtain ⟨U, _, _, ht, H, hHK, hw, hfU, supp⟩ := build t
  have full : (⊤ : Opens X.toSheafedSpace) ≤ U := by
    intro x _
    have h : x ∈ ⋃ i ∈ t, Set.range (j i).val.hom.base := cov ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨hit, hx⟩ := Set.mem_iUnion.mp hi
    exact ht i hit hx
  refine ⟨H, hHK, (hasFiniteAffinePresentations_iff_onAffineOpens _).mpr ?_, hw, fun x hx => supp x (full trivial) hx⟩
  intro B k hk
  exact hfU _ _ hk (fun _ _ => full trivial)

end NagataVerification.PointedMonoidScheme.IdealSheaf

namespace NagataVerification.PointedMonoidScheme.IdealSheaf

open TopologicalSpace
universe u
variable {X : PointedMonoidScheme.{u}}

/-- Every quasi-compact open of a quasi-compact quasi-separated pointed monoid
scheme is the ordinary complement of the vanishing locus of a quasi-coherent,
locally finitely generated ideal. -/
theorem exists_finite_ideal_with_unitLocus (compact : IsQuasiCompactScheme X)
    (qs : IsQuasiSeparatedScheme X) (W : Opens X.toSheafedSpace) (cw : IsCompact W.carrier) :
    ∃ H : IdealSheaf X, H.IsQuasiCoherent ∧ H.HasFiniteAffinePresentations ∧ H.unitLocus = W := by
  have fq : (unitIdeal X).HasFiniteAffinePresentations := unitIdeal_hasFiniteAffinePresentations
  obtain ⟨H, _, hf, hW, hsub⟩ := exists_extension_of_quasiCompact_open compact qs W cw
    (unitIdeal X) fq.isQuasiCoherent (unitIdeal (X.restrict W)) unitIdeal_hasFiniteAffinePresentations
    (fun _ _ _ => trivial)
  refine ⟨H, hf.isQuasiCoherent, hf, le_antisymm hsub ?_⟩
  intro x hx
  apply (mem_unitLocus_restrict_iff H W ⟨x,hx⟩).mp
  rw [hW]
  exact mem_unitLocus_unitIdeal _

end NagataVerification.PointedMonoidScheme.IdealSheaf
