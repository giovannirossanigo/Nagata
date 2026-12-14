import NagataVerification.Proposition3_10
import NagataVerification.Definition3_9
import NagataVerification.Definition3_12

set_option linter.style.header false

/-!
# Theorem 3.15 — the valuative criteria

Valuative existence characterizes universal closedness for quasi-compact
morphisms. Valuative uniqueness characterizes universal closedness of the
quasi-compact diagonal. The separate counterexample module disproves the
converse implications to separatedness and properness in the manuscript.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.PointedMonoidScheme.CongruencePoint

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace
universe u
variable {X Y : PointedMonoidScheme.{u}}

private theorem affine_closure {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (g : affine B ⟶ affine A) (F : Set (CongruencePoint (affine B))) (hF : IsClosed F)
    (p : CongruencePoint (affine A)) (hp : p ∈ closure (map g '' F)) :
    ∃ q ∈ F, map g q ⤳ p := by
  let k := PointedMonoidSpectrum.coordinateMap g.val
  have ek : affineMap k = g := Subtype.ext
    (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap g.val g.property)
  rw [← ek] at hp ⊢
  let a := affineHomeomorph (A := A)
  let b := affineHomeomorph (A := B)
  have commute (q : CongruencePoint (affine B)) :
      a (map (affineMap k) q) = PrimeCongruence.comap k (b q) := toAffine_map k q
  have images : a '' (map (affineMap k) '' F) = PrimeCongruence.comap k '' (b '' F) := by
    rw [Set.image_image, Set.image_image]
    exact congrArg (fun h => h '' F) (funext commute)
  have hp' : a p ∈ closure (PrimeCongruence.comap k '' (b '' F)) := by
    rw [← images, ← a.image_closure]
    exact ⟨p, hp, rfl⟩
  obtain ⟨_, ⟨q,hq,rfl⟩, h⟩ := PrimeCongruence.exists_specializes_of_mem_closure_image k
    (b '' F) (b.isClosedMap _ hF) hp'
  rw [← commute] at h
  exact ⟨q, hq, by simpa only [Homeomorph.symm_apply_apply] using h.map a.symm.continuous⟩

private theorem closure_over_affine {A : PointedCommMonCat.{u}} (f : X ⟶ affine A)
    (hc : IsCompact (Set.univ : Set X.toSheafedSpace)) (F : Set (CongruencePoint X))
    (hF : IsClosed F) (p : CongruencePoint (affine A)) (hp : p ∈ closure (map f '' F)) :
    ∃ q ∈ F, map f q ⤳ p := by
  classical
  choose B j hj hit using exists_affineChart X
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => Set.range (j x).val.hom.base)
    (fun x => (hj x).base_open.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨x, hit x⟩)
  let piece (x : X.toSheafedSpace) := map (j x ≫ f) '' (map (j x) ⁻¹' F)
  have im : map f '' F = ⋃ x ∈ t, piece x := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ q.point))
      obtain ⟨hxt,hh⟩ := Set.mem_iUnion.mp hx
      have hr : q ∈ Set.range (map (j x)) := by rw [range_map_openImmersion]; exact hh
      obtain ⟨r,rfl⟩ := hr
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxt, r, hq, map_comp _ _ _⟩⟩
    · intro hy
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hy
      obtain ⟨_,r,hr,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨map (j x) r, hr, (map_comp _ _ _).symm⟩
  rw [im, t.closure_biUnion] at hp
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hp
  obtain ⟨_,hr⟩ := Set.mem_iUnion.mp hx
  obtain ⟨q,hq,h⟩ := affine_closure (j x ≫ f) _ (hF.preimage (continuous_map _)) p hr
  exact ⟨map (j x) q, hq, (map_comp _ _ _) ▸ h⟩

/-- For a quasi-compact scheme morphism, every point in the closure of the
image of a closed congruence subset specializes from a point of that image. -/
theorem exists_specializes_of_mem_closure_image (f : X ⟶ Y) (hc : IsQuasiCompact f)
    (F : Set (CongruencePoint X)) (hF : IsClosed F) (p : CongruencePoint Y)
    (hp : p ∈ closure (map f '' F)) : ∃ q ∈ F, map f q ⤳ p := by
  obtain ⟨A, j, hj, hy⟩ := exists_affineChart Y p.point
  have hr : p ∈ Set.range (map j) := by rw [range_map_openImmersion]; exact hy
  obtain ⟨y, rfl⟩ := hr
  let l := openBaseChangeFst f j
  let k := openBaseChangeSnd f j
  have sq := openBaseChange_isPullback f j
  have prop := openPullback_properties sq
  have compact : IsCompact (Set.univ : Set (openBaseChange f j).toSheafedSpace) := by
    apply prop.1.base_open.isEmbedding.isCompact_iff.mpr
    rw [Set.image_univ, prop.2]
    apply hc _ hj.base_open.isOpen_range
    rw [← Set.image_univ]
    exact affineSpectrum_isCompact.image j.val.hom.base.hom.continuous
  have hy' : y ∈ map j ⁻¹' closure (map f '' F) := hp
  rw [(isOpenEmbedding_map j).isOpenMap.preimage_closure_eq_closure_preimage (continuous_map _),
    chart_preimage_image sq] at hy'
  obtain ⟨q, hq, h⟩ := closure_over_affine k compact _ (hF.preimage (continuous_map l)) y hy'
  have eq : map f (map l q) = map j (map k q) :=
    (map_comp l f q).symm.trans ((congrArg (fun m => map m q) sq.w).trans (map_comp k j q))
  exact ⟨map l q, hq, eq.symm ▸ h.map (continuous_map j)⟩

/-- Closedness on congruence spaces for a quasi-compact scheme morphism
is equivalent to lifting specializations of congruence points. -/
theorem isClosedMap_iff_specializing (f : X ⟶ Y) (hc : IsQuasiCompact f) :
    IsClosedMap (map f) ↔ SpecializingMap (map f) := by
  refine ⟨IsClosedMap.specializingMap, fun hs F hF => ?_⟩
  apply closure_subset_iff_isClosed.mp
  intro p hp
  obtain ⟨q,hq,h⟩ := exists_specializes_of_mem_closure_image f hc F hF p hp
  obtain ⟨s,hs',eq⟩ := hs h
  exact ⟨s, hs'.mem_closed hF hq, eq⟩

end NagataVerification.PointedMonoidScheme.CongruencePoint

namespace NagataVerification.PointedMonoidScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Existence in all valuation-monoid squares, without any condition on the generic arrow. -/
def HasValuativeExistence (f : X ⟶ Y) : Prop :=
  ∀ (R K : Type u) [CommMonoidWithZero R] [CommGroupWithZero K]
    (e : R →*₀ K), IsValuationIn e → ∀ (b : affine R ⟶ Y) (a : affine K ⟶ X),
    a ≫ f = affineMap e ≫ b → ∃ l : affine R ⟶ X, l ≫ f = b ∧ affineMap e ≫ l = a

namespace CongruencePoint

private noncomputable def fieldPoint (K : Type u) [CommGroupWithZero K] :
    CongruencePoint (affine K) :=
  affineHomeomorph.symm (PrimeCongruence.ofMap (MonoidWithZeroHom.id K))

private theorem toAffine_fieldPoint (K : Type u) [CommGroupWithZero K] :
    toAffine (fieldPoint K) = PrimeCongruence.ofMap (MonoidWithZeroHom.id K) :=
  affineHomeomorph.apply_symm_apply _

private theorem comap_id_relation {A K : Type u} [CommMonoidWithZero A] [CommGroupWithZero K]
    (k : A →*₀ K) : toAffine (map (affineMap k) (fieldPoint K)) = PrimeCongruence.ofMap k := by
  rw [toAffine_map, toAffine_fieldPoint]
  exact PrimeCongruence.ext (fun _ _ => Iff.rfl)

private theorem specializes_from_field {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K]
    (e : R →*₀ K) (he : Function.Injective e) (z : CongruencePoint (affine R)) :
    map (affineMap e) (fieldPoint K) ⤳ z := by
  apply affineHomeomorph.isInducing.specializes_iff.mp
  change toAffine _ ⤳ toAffine z
  rw [comap_id_relation, PrimeCongruence.specializes_iff]
  exact fun a b h => (he h) ▸ (toAffine z).relation.refl a

private theorem chart_specialization {f : X ⟶ Y} (hf : HasValuativeExistence f)
    {A B : PointedCommMonCat.{u}} (g : A →*₀ B) (i : affine B ⟶ X) (j : affine A ⟶ Y)
    (eq : i ≫ f = affineMap g ≫ j) (x : CongruencePoint (affine B)) (y : CongruencePoint (affine A))
    (hxy : map (affineMap g) x ⤳ y) :
    ∃ z : CongruencePoint X, map i x ⤳ z ∧ map f z = map j y := by
  let c := toAffine x
  let p := toAffine y
  have : Nontrivial c.relation.Quotient := c.quotient_cancellative.1
  have : IsCancelMulZero c.relation.Quotient := c.quotient_cancellative.2
  let K := PointedFractionGroup c.relation.Quotient
  let ι := pointedFractionGroupMap c.relation.Quotient
  let k : B →*₀ K := ι.comp (congruenceQuotientMap c.relation)
  have ker (a b : B) : k a = k b ↔ c.relation a b :=
    (pointedFractionGroupMap_injective _).eq_iff.trans (congruenceQuotientMap_eq_iff _ a b)
  have spec := hxy.map (continuous_toAffine (A := A))
  rw [toAffine_map, PrimeCongruence.specializes_iff] at spec
  obtain ⟨V, v, q, eqk, eqp, _⟩ := exists_valuation_realizing_specialization (k.comp g) p
    (fun a b h => spec ((ker (g a) (g b)).mp h))
  let e := V.inclusion
  let generic := fieldPoint K
  let special := (affineHomeomorph (A := V.carrier)).symm q
  have gen : map (affineMap k) generic = x := by
    apply toAffine_bijective.1
    exact (comap_id_relation k).trans (PrimeCongruence.ext ker)
  have closed : map (affineMap v) special = y := by
    apply toAffine_bijective.1
    exact (toAffine_map v special).trans
      ((congrArg (PrimeCongruence.comap v) (affineHomeomorph.apply_symm_apply q)).trans eqp)
  have triangle : affineMap k ≫ affineMap g = affineMap e ≫ affineMap v := by
    have a : affineMap (k.comp g) = affineMap k ≫ affineMap g :=
      Subtype.ext (PointedMonoidSpectrum.affineSheafedSpaceMap_comp g k)
    have b : affineMap (e.comp v) = affineMap e ≫ affineMap v :=
      Subtype.ext (PointedMonoidSpectrum.affineSheafedSpaceMap_comp v e)
    exact a.symm.trans ((congrArg affineMap eqk.symm).trans b)
  have sq : (affineMap k ≫ i) ≫ f = affineMap e ≫ affineMap v ≫ j := by
    rw [Category.assoc,eq,← Category.assoc,triangle,Category.assoc]
  obtain ⟨l,hl,hg⟩ := hf _ _ e V.isValuationIn (affineMap v ≫ j) (affineMap k ≫ i) sq
  refine ⟨map l special, ?_, ?_⟩
  · have h := (specializes_from_field e V.isValuationIn.injective special).map (continuous_map l)
    have eg : map l (map (affineMap e) generic) = map i x := by
      rw [← map_comp, hg, map_comp, gen]
    exact eg ▸ h
  · rw [← map_comp,hl,map_comp,closed]

/-- The valuative existence test lifts specializations of arbitrary congruence points. -/
theorem specializingMap_of_valuative {f : X ⟶ Y} (hf : HasValuativeExistence f) :
    SpecializingMap (map f) := by
  intro x y hxy
  obtain ⟨A, j, hj, hy⟩ := exists_affineChart Y y.point
  have yr : y ∈ Set.range (map j) := by rw [range_map_openImmersion]; exact hy
  obtain ⟨y',rfl⟩ := yr
  have xr : map f x ∈ Set.range (map j) :=
    (specializes_iff_forall_open.mp hxy) _ (isOpenEmbedding_map j).isOpen_range ⟨y',rfl⟩
  let l := openBaseChangeFst f j
  let k := openBaseChangeSnd f j
  have sq := openBaseChange_isPullback f j
  have pre := (openPullback_properties sq).2
  have xl : x ∈ Set.range (map l) := by
    rw [range_map_openImmersion, pre]
    rw [range_map_openImmersion] at xr
    exact xr
  obtain ⟨r,rfl⟩ := xl
  obtain ⟨B, i, hi, hr⟩ := exists_affineChart (openBaseChange f j) r.point
  have ri : r ∈ Set.range (map i) := by rw [range_map_openImmersion]; exact hr
  obtain ⟨s,rfl⟩ := ri
  let g := PointedMonoidSpectrum.coordinateMap (i ≫ k).val
  have eg : affineMap g = i ≫ k := Subtype.ext
    (PointedMonoidSpectrum.affineSheafedSpaceMap_coordinateMap (i ≫ k).val (i ≫ k).property)
  have comm : (i ≫ l) ≫ f = affineMap g ≫ j := by rw [eg,Category.assoc,Category.assoc,sq.w]
  have same : map j (map (affineMap g) s) = map f (map l (map i s)) := by
    rw [← map_comp, ← comm, map_comp, map_comp i l]
  have localSpec : map (affineMap g) s ⤳ y' :=
    (isOpenEmbedding_map j).isInducing.specializes_iff.mp (same.symm ▸ hxy)
  obtain ⟨z,hz,hf'⟩ := chart_specialization hf g (i ≫ l) j comm s y' localSpec
  exact ⟨z,(map_comp i l s) ▸ hz,hf'⟩

end CongruencePoint

theorem HasValuativeExistence.isClosedMap {f : X ⟶ Y} (hf : HasValuativeExistence f)
    (hc : IsQuasiCompact f) : IsClosedMap (CongruencePoint.map f) :=
  (CongruencePoint.isClosedMap_iff_specializing f hc).mpr
    (CongruencePoint.specializingMap_of_valuative hf)

/-- Every existing base change preserves the valuative existence property. -/
theorem HasValuativeExistence.baseChange {T P : PointedMonoidScheme.{u}} {f : X ⟶ Y}
    {g : T ⟶ Y} {a : P ⟶ X} {b : P ⟶ T} (hf : HasValuativeExistence f)
    (sq : IsPullback a b f g) : HasValuativeExistence b := by
  intro R K _ _ e he d c w
  have wc : (c ≫ a) ≫ f = affineMap e ≫ d ≫ g := by
    rw [Category.assoc,sq.w,← Category.assoc,w,Category.assoc]
  obtain ⟨l,hl,hc⟩ := hf _ _ e he (d ≫ g) (c ≫ a) wc
  obtain ⟨v,hv,hd⟩ := sq.exists_lift l d hl
  refine ⟨v,hd, sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc,hv,hc]
  · rw [Category.assoc,hd,w]

/-- Valuative existence and quasi-compactness give closedness for every pullback square. -/
theorem HasValuativeExistence.isClosedMap_baseChange {T P : PointedMonoidScheme.{u}} {f : X ⟶ Y}
    {g : T ⟶ Y} {a : P ⟶ X} {b : P ⟶ T} (hf : HasValuativeExistence f)
    (hc : IsQuasiCompact f) (sq : IsPullback a b f g) : IsClosedMap (CongruencePoint.map b) :=
  (hf.baseChange sq).isClosedMap (hc.baseChange sq)

/-- The existence part of the valuative criterion implies universal closedness
for every quasi-compact morphism of pointed monoid schemes. -/
theorem HasValuativeExistence.isUniversallyClosed {f : X ⟶ Y}
    (hf : HasValuativeExistence f) (hc : IsQuasiCompact f) : IsUniversallyClosed f :=
  ⟨fun _ _ => inferInstance, fun _ _ _ _ _ sq => hf.isClosedMap_baseChange hc sq⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme.CongruencePoint

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {T : PointedMonoidScheme.{u}}

/-- A specialization centered over the closed point of a valuation monoid
forces the generic coordinate homomorphism to take its values in that monoid. -/
private theorem factor_valuation_at_center {B R K : Type u} [CommMonoidWithZero B]
    [CommMonoidWithZero R] [Nontrivial R] [CommGroupWithZero K] (e : R →*₀ K) (he : IsValuationIn e)
    (v : R →*₀ B) (k : B →*₀ K) (over : k.comp v = e) (p : PrimeCongruence B)
    (spec : ∀ x y, k x = k y → p.relation x y)
    (center : (p.comap v).nullIdeal = maximalPoint) :
    ∃ l : B →*₀ R, e.comp l = k ∧ l.comp v = MonoidWithZeroHom.id R := by
  have contains (b : B) : k b ∈ Set.range e := by
    by_contra miss
    have nz : k b ≠ 0 := fun h => miss ⟨0,(map_zero e).trans h.symm⟩
    obtain ⟨r,hr⟩ := (he.total _ nz).resolve_left miss
    have nonunit : ¬ IsUnit r := by
      rintro ⟨w,rfl⟩
      apply miss
      refine ⟨↑w⁻¹,?_⟩
      calc
        e (↑w⁻¹ : R) = (e (↑w : R))⁻¹ := (Units.val_inv_eq_inv_val (Units.map e.toMonoidHom w))
        _ = k b := by rw [hr,inv_inv]
    have h : r ∈ (p.comap v).nullIdeal.asIdeal := center ▸ nonunit
    change p.relation (v r) (v 0) at h
    rw [map_zero] at h
    have one := spec (v r * b) 1 (by
      rw [map_mul,show k (v r) = e r from DFunLike.congr_fun over r,hr,inv_mul_cancel₀ nz,map_one])
    have zero : p.relation (v r * b) 0 := by simpa using p.relation.mul h (p.relation.refl b)
    exact p.proper (p.relation.trans (p.relation.symm zero) one)
  choose t ht using contains
  let l : B →*₀ R := {
    toFun := t
    map_zero' := he.injective ((ht 0).trans ((map_zero k).trans (map_zero e).symm))
    map_one' := he.injective ((ht 1).trans ((map_one k).trans (map_one e).symm))
    map_mul' := fun a b => he.injective (by rw [ht,map_mul,map_mul,ht,ht]) }
  refine ⟨l,MonoidWithZeroHom.ext ht,MonoidWithZeroHom.ext fun r => he.injective ?_⟩
  exact (ht (v r)).trans (DFunLike.congr_fun over r)

private theorem fieldPoint_point (K : Type u) [CommGroupWithZero K] : (fieldPoint K).point = maximalPoint := by
  rw [← nullIdeal_toAffine,toAffine_fieldPoint]
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro a
  change (a = 0) ↔ ¬ IsUnit a
  simp [isUnit_iff_ne_zero]

/-- A closed congruence-space map over the spectrum of a valuation monoid
extends every section of its generic fiber across the closed point. -/
private theorem lift_over_valuation {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K]
    (e : R →*₀ K) (he : IsValuationIn e) (g : T ⟶ affine R) (a : affine K ⟶ T)
    (triangle : a ≫ g = affineMap e) (closed : IsClosedMap (map g)) :
    ∃ l : affine R ⟶ T, l ≫ g = 𝟙 _ ∧ affineMap e ≫ l = a := by
  have : Nontrivial R := he.nontrivial
  let gen := fieldPoint K
  let z := affineHomeomorph.symm (PrimeCongruence.ofPrimeIdeal (maximalPoint (A := R)))
  have sz : map g (map a gen) ⤳ z := by
    rw [← map_comp,triangle]
    exact specializes_from_field e he.injective z
  obtain ⟨w,ws,wg⟩ := closed.specializingMap sz
  obtain ⟨B,i,hi,b,hb⟩ := exists_affineChart T w.point
  have wr : w ∈ Set.range (map i) := by rw [range_map_openImmersion]; exact ⟨b,hb⟩
  obtain ⟨w',rfl⟩ := wr
  have ar := (specializes_iff_forall_open.mp ws) _ (isOpenEmbedding_map i).isOpen_range ⟨w',rfl⟩
  rw [range_map_openImmersion] at ar
  have hit : a.val.hom.base maximalPoint ∈ Set.range i.val.hom.base := by
    change a.val.hom.base gen.point ∈ Set.range i.val.hom.base at ar
    exact fieldPoint_point K ▸ ar
  obtain ⟨a',ea⟩ := affine_factors_open a i hit
  let k := coordinateMap a'.val
  let v := coordinateMap (i ≫ g).val
  have ek : affineMap k = a' := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ a'.property)
  have ev : affineMap v = i ≫ g := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ (i ≫ g).property)
  have over : k.comp v = e := by
    apply affineSheafedSpaceMap_injective
    apply congrArg Subtype.val (show affineMap (k.comp v) = affineMap e from ?_)
    rw [show affineMap (k.comp v) = affineMap k ≫ affineMap v from Subtype.ext (affineSheafedSpaceMap_comp v k),
      ev,ek,← Category.assoc,ea,triangle]
  have localSpec : map (affineMap k) gen ⤳ w' := by
    apply (isOpenEmbedding_map i).isInducing.specializes_iff.mp
    rwa [← map_comp,ek,ea]
  have rel := localSpec.map (continuous_toAffine (A := B))
  rw [comap_id_relation,PrimeCongruence.specializes_iff] at rel
  have eqz : map (affineMap v) w' = z := by rw [ev,map_comp,wg]
  have ctr : (PrimeCongruence.comap v (toAffine w')).nullIdeal = maximalPoint := by
    rw [← toAffine_map,eqz,show toAffine z = _ from affineHomeomorph.apply_symm_apply _,
      PrimeCongruence.nullIdeal_ofPrimeIdeal]
  obtain ⟨l,el,lv⟩ := factor_valuation_at_center e he v k over (toAffine w') (fun _ _ h => rel h) ctr
  refine ⟨affineMap l ≫ i,?_,?_⟩
  · rw [Category.assoc,← ev,← show affineMap (l.comp v) = affineMap l ≫ affineMap v from
      Subtype.ext (affineSheafedSpaceMap_comp v l),lv]
    exact Subtype.ext affineSheafedSpaceMap_id
  · rw [← Category.assoc,← show affineMap (e.comp l) = affineMap e ≫ affineMap l from
      Subtype.ext (affineSheafedSpaceMap_comp l e),el,ek,ea]

end NagataVerification.PointedMonoidScheme.CongruencePoint

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Universal closedness on congruence spaces gives a lift of every valuation square. -/
theorem IsUniversallyClosed.hasValuativeExistence {f : X ⟶ Y}
    (hf : IsUniversallyClosed f) : HasValuativeExistence f := by
  intro R K _ _ e he b a eq
  let sq := IsPullback.of_hasPullback f b
  obtain ⟨m,ma,mb⟩ := sq.exists_lift a (affineMap e) eq
  obtain ⟨l,lr,lg⟩ := CongruencePoint.lift_over_valuation e he (pullback.snd f b) m mb
    (hf.2 _ _ b _ _ sq)
  refine ⟨l ≫ pullback.fst f b,?_,?_⟩
  · rw [Category.assoc,sq.w,← Category.assoc,lr,Category.id_comp]
  · rw [← Category.assoc,lg,ma]

/-- The valuative existence equivalence in Theorem 3.15. -/
theorem isUniversallyClosed_iff_valuativeExistence (f : X ⟶ Y) (hc : IsQuasiCompact f) :
    IsUniversallyClosed f ↔ HasValuativeExistence f :=
  ⟨IsUniversallyClosed.hasValuativeExistence,fun h => h.isUniversallyClosed hc⟩

/-- At most one lift of a given valuation square. -/
def HasValuativeUniqueness (f : X ⟶ Y) : Prop :=
  ∀ (R K : Type u) [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K),
    IsValuationIn e → ∀ (l m : affine R ⟶ X), l ≫ f = m ≫ f → affineMap e ≫ l = affineMap e ≫ m → l = m

/-- For a separated morphism the affine equality locus of two putative lifts
is a congruence quotient through which the generic point factors. Injectivity
of the valuation inclusion forces that quotient to be trivial. -/
theorem IsSeparated.hasValuativeUniqueness {f : X ⟶ Y} (hf : IsSeparated f) : HasValuativeUniqueness f := by
  intro R K _ _ e he l m base generic
  obtain ⟨C,k,hk,eq,univ⟩ := hf.hasClosedDiagonal (.of R) l m base
  obtain ⟨t,ht,_⟩ := univ _ (affineMap e) generic
  let v := coordinateMap t.val
  have ev : affineMap v = t := Subtype.ext (affineSheafedSpaceMap_coordinateMap _ t.property)
  have comp : v.comp k = e := by
    have h : affineMap (v.comp k) = affineMap e := by
      rw [show affineMap (v.comp k) = affineMap v ≫ affineMap k from Subtype.ext (affineSheafedSpaceMap_comp k v),
        ev,ht]
    exact affineSheafedSpaceMap_injective (congrArg Subtype.val h)
  let iso := MulEquiv.ofBijective k ⟨fun a b h => he.injective
    ((DFunLike.congr_fun comp a).symm.trans ((congrArg v h).trans (DFunLike.congr_fun comp b))),hk⟩
  let r := affineMap iso.symm.toMonoidWithZeroHom
  have sec : r ≫ affineMap k = 𝟙 _ :=
    (Subtype.ext (affineSheafedSpaceMap_comp k iso.symm.toMonoidWithZeroHom).symm).trans
      ((congrArg affineMap (MonoidWithZeroHom.ext (fun a => iso.symm_apply_apply a) :
        iso.symm.toMonoidWithZeroHom.comp k = MonoidWithZeroHom.id R)).trans
        (Subtype.ext affineSheafedSpaceMap_id))
  simpa only [← Category.assoc,sec,Category.id_comp] using congrArg (r ≫ ·) eq

/-- Uniqueness of valuation lifts for a morphism gives existence of valuation
lifts for its diagonal, by comparing the two component maps. -/
theorem HasValuativeUniqueness.diagonal {f : X ⟶ Y} (h : HasValuativeUniqueness f) :
    HasValuativeExistence (pullback.diagonal f) := by
  intro R K _ _ e he b a eq
  let l := b ≫ pullback.fst f f
  let m := b ≫ pullback.snd f f
  have g₁ : affineMap e ≫ l = a := by
    simpa only [l,Category.assoc,pullback.diagonal_fst,Category.comp_id] using
      congrArg (· ≫ pullback.fst f f) eq.symm
  have g₂ : affineMap e ≫ m = a := by
    simpa only [m,Category.assoc,pullback.diagonal_snd,Category.comp_id] using
      congrArg (· ≫ pullback.snd f f) eq.symm
  have same : l = m := h _ _ e he l m (by simp only [l,m,Category.assoc,pullback.condition]) (g₁.trans g₂.symm)
  refine ⟨l,?_,g₁⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.diagonal_fst,Category.comp_id]
  · rw [Category.assoc,pullback.diagonal_snd,Category.comp_id,same]

/-- For a quasi-separated morphism valuative uniqueness suffices to make the
image of the diagonal closed on the congruence space. -/
theorem HasValuativeUniqueness.isClosed_diagonal_range {f : X ⟶ Y} (h : HasValuativeUniqueness f)
    (qs : IsQuasiSeparated f) : IsClosed (Set.range (CongruencePoint.map (pullback.diagonal f))) := by
  obtain ⟨_,qc⟩ := qs
  exact (h.diagonal.isClosedMap qc).isClosed_range

/-- A lift through the diagonal makes the two components of a valuation test equal. -/
theorem valuativeUniqueness_of_diagonal {f : X ⟶ Y}
    (h : HasValuativeExistence (pullback.diagonal f)) : HasValuativeUniqueness f := by
  intro R K _ _ e he l m base generic
  let b := pullback.lift l m base
  have eq : (affineMap e ≫ l) ≫ pullback.diagonal f = affineMap e ≫ b := by
    apply pullback.hom_ext
    · simp only [Category.assoc,pullback.diagonal_fst,Category.comp_id,b,pullback.lift_fst]
    · simpa only [Category.assoc,pullback.diagonal_snd,Category.comp_id,b,pullback.lift_snd] using (show affineMap e ≫ l = affineMap e ≫ m from generic)
  obtain ⟨v,hv,_⟩ := h _ _ e he b (affineMap e ≫ l) eq
  have vl : v = l := by
    simpa only [Category.assoc,pullback.diagonal_fst,Category.comp_id,b,pullback.lift_fst] using
      congrArg (· ≫ pullback.fst f f) hv
  have vm : v = m := by
    simpa only [Category.assoc,pullback.diagonal_snd,Category.comp_id,b,pullback.lift_snd] using
      congrArg (· ≫ pullback.snd f f) hv
  exact vl.symm.trans vm

/-- The exact property detected by valuative uniqueness for a quasi-separated morphism. -/
theorem valuativeUniqueness_iff_universallyClosed_diagonal {f : X ⟶ Y} (qs : IsQuasiSeparated f) :
    HasValuativeUniqueness f ↔ IsUniversallyClosed (pullback.diagonal f) := by
  obtain ⟨_,qc⟩ := qs
  exact ⟨fun h => h.diagonal.isUniversallyClosed qc,fun h => valuativeUniqueness_of_diagonal h.hasValuativeExistence⟩

/-- Over any base, for a separated finite-type morphism, valuative existence
alone is equivalent to properness. -/
theorem isProper_iff_valuativeExistence_of_separated {f : X ⟶ Y} (s : IsSeparated f) (ft : OfFiniteType f) :
    IsProper f ↔ HasValuativeExistence f :=
  ⟨fun p => p.2.2.hasValuativeExistence,fun h => ⟨s,ft,h.isUniversallyClosed ft.2⟩⟩

/-- A proper morphism supplies a unique lift for every valuation diagram. -/
theorem IsProper.existsUnique_valuativeLift {f : X ⟶ Y} (hf : IsProper f)
    {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K) (he : IsValuationIn e)
    (b : affine R ⟶ Y) (a : affine K ⟶ X) (eq : a ≫ f = affineMap e ≫ b) :
    ∃! l : affine R ⟶ X, l ≫ f = b ∧ affineMap e ≫ l = a := by
  obtain ⟨l,hl,hg⟩ := hf.2.2.hasValuativeExistence _ _ e he b a eq
  exact ⟨l,⟨hl,hg⟩,fun m hm => hf.1.hasValuativeUniqueness _ _ e he m l
    (hm.1.trans hl.symm) (hm.2.trans hg.symm)⟩

end NagataVerification.PointedMonoidScheme
