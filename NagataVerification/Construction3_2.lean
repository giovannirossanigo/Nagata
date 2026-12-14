import NagataVerification.Definition3_1
import NagataVerification.Definition2_20

set_option linter.style.header false

/-!
# Construction 3.2 — the null-ideal map

STATUS: The scheme congruence-space functor and null-ideal map are constructed.
The affine comparison is a natural homeomorphism. The projection is continuous
and surjective, and open immersions give exactly the inverse images of their
ordinary open images.
-/

namespace NagataVerification.PrimeCongruence

variable {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]

/-- The null ideal of a prime congruence is an ordinary prime ideal. -/
def nullIdeal (p : PrimeCongruence A) : PointedMonoidSpectrum A where
  asIdeal := congruenceNullIdeal p.relation
  zero_mem := zero_mem_congruenceNullIdeal _
  one_notMem h := p.proper (p.relation.symm h)
  prime a b h := by
    change p.relation (a * b) 0 at h
    exact p.cancel a b 0 ((mul_zero a).symm ▸ h)

theorem continuous_nullIdeal : Continuous (nullIdeal (A := A)) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact isOpen_inequality a 0

theorem nullIdeal_comap (f : A →*₀ B) (p : PrimeCongruence B) :
    nullIdeal (comap f p) = PointedMonoidSpectrum.comap f (nullIdeal p) := by
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro a
  change p.relation (f a) (f 0) ↔ p.relation (f a) 0
  rw [map_zero]

/-- The two-class relation for a prime ideal identifies all its elements
with zero and all elements of the complement with one. -/
def ofPrimeIdeal (p : PointedMonoidSpectrum A) : PrimeCongruence A where
  relation := {
    r := fun a b => (a ∈ p.asIdeal ↔ b ∈ p.asIdeal)
    iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
    mul' := by
      intro a b c d hab hcd
      have H (x y : A) : x * y ∈ p.asIdeal ↔ x ∈ p.asIdeal ∨ y ∈ p.asIdeal :=
        ⟨p.prime x y, fun h => h.elim
          (fun hx => by simpa only [mul_comm y x] using p.asIdeal.mul_mem y hx)
          (fun hy => p.asIdeal.mul_mem x hy)⟩
      exact (H _ _).trans ((hab.or hcd).trans (H _ _).symm) }
  proper h := p.one_notMem (h.mp p.zero_mem)
  cancel t a b h := by
    by_cases ht : t ∈ p.asIdeal
    · exact Or.inl ⟨fun _ => p.zero_mem, fun _ => ht⟩
    · exact Or.inr ⟨fun ha => (p.prime _ _ (h.mp (p.asIdeal.mul_mem t ha))).resolve_left ht,
        fun hb => (p.prime _ _ (h.mpr (p.asIdeal.mul_mem t hb))).resolve_left ht⟩

theorem nullIdeal_ofPrimeIdeal (p : PointedMonoidSpectrum A) : nullIdeal (ofPrimeIdeal p) = p := by
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro x
  change (x ∈ p.asIdeal ↔ 0 ∈ p.asIdeal) ↔ x ∈ p.asIdeal
  exact ⟨fun h => h.mpr p.zero_mem, fun hx => ⟨fun _ => p.zero_mem, fun _ => hx⟩⟩

theorem nullIdeal_surjective : Function.Surjective (nullIdeal (A := A)) :=
  fun p => ⟨ofPrimeIdeal p, nullIdeal_ofPrimeIdeal p⟩

end NagataVerification.PrimeCongruence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Opposite TopologicalSpace PointedMonoidSheafedSpace
universe u
variable {X Y Z : PointedMonoidScheme.{u}}

/-- The pointed stalk of the structure sheaf. -/
noncomputable abbrev localMonoid (X : PointedMonoidScheme.{u}) (x : X.toSheafedSpace) :=
  (monoidPresheaf X.toSheafedSpace.presheaf).stalk x

noncomputable instance localMonoidCommMonoidWithZero (X : PointedMonoidScheme.{u})
    (x : X.toSheafedSpace) : CommMonoidWithZero (localMonoid X x) :=
  stalkCommMonoidWithZero X.toSheafedSpace.presheaf x

/-- A congruence point is supported at the null ideal of its stalk congruence. -/
structure CongruencePoint (X : PointedMonoidScheme.{u}) where
  point : X.toSheafedSpace
  prime : PrimeCongruence (localMonoid X point)
  supported : ∀ a, prime.relation a 0 ↔ ¬ IsUnit a

namespace CongruencePoint

/-- The inequality locus of two sections on a common open. -/
def sectionInequality (U : Opens X.toSheafedSpace) (a b : X.toSheafedSpace.presheaf.obj (op U)) :
    Set (CongruencePoint X) :=
  {p | ∃ h : p.point ∈ U, ¬ p.prime.relation
    (pointedGerm X.toSheafedSpace.presheaf U p.point h a)
    (pointedGerm X.toSheafedSpace.presheaf U p.point h b)}

instance : TopologicalSpace (CongruencePoint X) :=
  generateFrom {W | ∃ U a b, sectionInequality (X := X) U a b = W}

theorem isOpen_sectionInequality (U : Opens X.toSheafedSpace)
    (a b : X.toSheafedSpace.presheaf.obj (op U)) : IsOpen (sectionInequality U a b) :=
  isOpen_generateFrom_of_mem ⟨U, a, b, rfl⟩

theorem preimage_open (U : Opens X.toSheafedSpace) :
    point ⁻¹' (U : Set X.toSheafedSpace) = sectionInequality U 0 1 := by
  ext p
  constructor
  · intro h
    refine ⟨h, ?_⟩
    simpa only [map_zero, map_one] using p.prime.proper
  · exact fun ⟨h, _⟩ => h

theorem continuous_point : Continuous (point (X := X)) := by
  apply continuous_def.mpr
  intro W hW
  rw [show W = ((⟨W, hW⟩ : Opens X.toSheafedSpace) : Set X.toSheafedSpace) from rfl,
    preimage_open]
  exact isOpen_sectionInequality _ _ _

/-- Pull back the prime congruence by the local homomorphism on stalks. -/
noncomputable def map (f : X ⟶ Y) (p : CongruencePoint X) : CongruencePoint Y where
  point := f.val.hom.base p.point
  prime := PrimeCongruence.comap (pointedStalkMap f.val p.point) p.prime
  supported a := by
    change p.prime.relation (pointedStalkMap f.val p.point a) (pointedStalkMap f.val p.point 0) ↔ _
    rw [map_zero, p.supported]
    exact not_congr ((isLocal_iff_stalkMap_isUnit_iff f.val).1 f.property p.point a)

theorem preimage_sectionInequality (f : X ⟶ Y) (U : Opens Y.toSheafedSpace)
    (a b : Y.toSheafedSpace.presheaf.obj (op U)) :
    map f ⁻¹' sectionInequality U a b =
      sectionInequality ((Opens.map f.val.hom.base).obj U)
        (f.val.hom.c.app (op U) a) (f.val.hom.c.app (op U) b) := by
  ext p
  change (∃ h : f.val.hom.base p.point ∈ U, ¬ p.prime.relation
    (monoidStalkMap f.val p.point (pointedGerm _ U _ h a))
    (monoidStalkMap f.val p.point (pointedGerm _ U _ h b))) ↔ _
  simp only [monoidStalkMap_germ]
  rfl

theorem continuous_map (f : X ⟶ Y) : Continuous (map f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, a, b, rfl⟩
  rw [preimage_sectionInequality]
  exact isOpen_sectionInequality _ _ _

theorem localMonoid_nontrivial (X : PointedMonoidScheme.{u}) (x : X.toSheafedSpace) :
    Nontrivial (localMonoid X x) := by
  obtain ⟨A, f, _, p, rfl⟩ := exists_affineChart X x
  refine ⟨0, 1, fun eq => ?_⟩
  have e := congrArg (pointedStalkMap f.val p) eq
  rw [map_zero, map_one] at e
  have hu : IsUnit (0 : localMonoid (affine A) p) := e ▸ isUnit_one
  have h := (PointedMonoidSpectrum.coefficientSection_isUnitAt_iff ⊤ (0 : A) p trivial).mp
  apply h _ p.zero_mem
  apply (isUnitAt_iff _ _ _ _ (by trivial)).mpr
  change IsUnit (pointedGerm (affine A).toSheafedSpace.presheaf ⊤ p trivial
    ((PointedMonoidSpectrum.coefficientSection ⊤) (0 : A)))
  rw [(PointedMonoidSpectrum.coefficientSection ⊤).map_zero]
  exact (pointedGerm (affine A).toSheafedSpace.presheaf ⊤ p trivial).map_zero.symm ▸ hu

/-- Every ordinary scheme point supports its two-class prime congruence. -/
noncomputable def ofPoint (x : X.toSheafedSpace) : CongruencePoint X := by
  letI := localMonoid_nontrivial X x
  let m := PointedMonoidSpectrum.maximalPoint (A := localMonoid X x)
  refine ⟨x, PrimeCongruence.ofPrimeIdeal m, fun a => ?_⟩
  change (a ∈ m.asIdeal ↔ 0 ∈ m.asIdeal) ↔ _
  exact ⟨fun h => h.mpr m.zero_mem, fun h => ⟨fun _ => m.zero_mem, fun _ => h⟩⟩

theorem point_surjective : Function.Surjective (point (X := X)) :=
  fun x => ⟨ofPoint x, rfl⟩


section Functoriality

theorem map_id (p : CongruencePoint X) : map (𝟙 X) p = p := by
  obtain ⟨x, c, hc⟩ := p
  have eid (a : localMonoid X x) :
      pointedStalkMap (𝟙 X.toSheafedSpace) x a = a := by
    obtain ⟨U, hx, s, rfl⟩ := (monoidPresheaf X.toSheafedSpace.presheaf).exists_germ_eq a
    exact monoidStalkMap_germ (𝟙 X.toSheafedSpace) x U hx s
  have H : PrimeCongruence.comap (pointedStalkMap (𝟙 X.toSheafedSpace) x) c = c := by
    apply PrimeCongruence.ext
    intro a b
    change c.relation (pointedStalkMap (𝟙 X.toSheafedSpace) x a)
      (pointedStalkMap (𝟙 X.toSheafedSpace) x b) ↔ _
    rw [eid, eid]
    rfl
  exact CongruencePoint.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, heq_of_eq H⟩

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p : CongruencePoint X) :
    map (f ≫ g) p = map g (map f p) := by
  apply CongruencePoint.mk.injEq _ _ _ _ _ _ |>.mpr
  refine ⟨rfl, heq_of_eq (PrimeCongruence.ext (fun a b => ?_))⟩
  change p.prime.relation (pointedStalkMap (f.val ≫ g.val) p.point a)
    (pointedStalkMap (f.val ≫ g.val) p.point b) ↔ _
  rw [pointedStalkMap_comp_apply, pointedStalkMap_comp_apply]
  rfl

/-- The congruence-space functor on pointed monoid schemes. -/
noncomputable def functor : PointedMonoidScheme.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (CongruencePoint X)
  map f := TopCat.ofHom ⟨map f, continuous_map f⟩
  map_id X := by ext p; exact map_id p
  map_comp f g := by ext p; exact map_comp f g p

end Functoriality

section OpenImmersions

open AlgebraicGeometry

private theorem stalk_bijective (f : X ⟶ Y) [h : SheafedSpace.IsOpenImmersion f.val]
    (x : X.toSheafedSpace) : Function.Bijective (pointedStalkMap f.val x) := by
  let g := PointedCommMonCat.forgetZero.mapPresheaf.map f.val.hom
  have : PresheafedSpace.IsOpenImmersion g := {
    base_open := h.base_open
    c_iso := fun U => by
      let s := f.val.hom.c.app (op (h.base_open.functor.obj U))
      have : IsIso s := h.c_iso U
      exact PointedCommMonCat.forgetZero.map_isIso s }
  exact ConcreteCategory.bijective_of_isIso (g.stalkMap x)

theorem range_map_openImmersion (f : X ⟶ Y) [SheafedSpace.IsOpenImmersion f.val] :
    Set.range (map f) = point ⁻¹' Set.range f.val.hom.base := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.point, rfl⟩
  · obtain ⟨y, c, hc⟩ := q
    rintro ⟨x, rfl⟩
    let k := pointedStalkMap f.val x
    let e := MulEquiv.ofBijective k (stalk_bijective f x)
    let p := PrimeCongruence.comap e.symm.toMonoidWithZeroHom c
    have supp (a : localMonoid X x) : p.relation a 0 ↔ ¬ IsUnit a := by
      change c.relation (e.symm a) (e.symm 0) ↔ _
      rw [map_zero, hc, MulEquiv.isUnit_map]
    refine ⟨⟨x, p, supp⟩, ?_⟩
    apply CongruencePoint.mk.injEq _ _ _ _ _ _ |>.mpr
    refine ⟨rfl, heq_of_eq (PrimeCongruence.ext (fun a b => ?_))⟩
    change c.relation (e.symm (e a)) (e.symm (e b)) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]

private theorem map_injective_openImmersion (f : X ⟶ Y) [h : SheafedSpace.IsOpenImmersion f.val] :
    Function.Injective (map f) := by
  rintro ⟨x, p, hp⟩ ⟨y, q, hq⟩ eq
  have exy : x = y := h.base_open.injective (congrArg point eq)
  subst y
  have e := ((CongruencePoint.mk.injEq _ _ _ _ _ _).mp eq).2
  have eq' : PrimeCongruence.comap (pointedStalkMap f.val x) p =
      PrimeCongruence.comap (pointedStalkMap f.val x) q := eq_of_heq e
  have epq := (PrimeCongruence.isClosedEmbedding_comap_of_surjective
    (pointedStalkMap f.val x) (stalk_bijective f x).2).injective eq'
  cases epq
  rfl

private theorem sectionInequality_transport {V U : Opens X.toSheafedSpace} (e : V = U)
    (s t : X.toSheafedSpace.presheaf.obj (op U)) :
    sectionInequality V (X.toSheafedSpace.presheaf.map (homOfLE e.le).op s)
      (X.toSheafedSpace.presheaf.map (homOfLE e.le).op t) = sectionInequality U s t := by
  subst V
  simp

/-- Every open immersion identifies its congruence space with the inverse image
of its ordinary open image. -/
theorem isOpenEmbedding_map (f : X ⟶ Y) [h : SheafedSpace.IsOpenImmersion f.val] :
    Topology.IsOpenEmbedding (map f) := by
  refine ⟨⟨⟨?_⟩, map_injective_openImmersion f⟩, ?_⟩
  · change generateFrom _ = induced _ (generateFrom _)
    rw [induced_generateFrom_eq]
    congr 1
    ext W
    constructor
    · rintro ⟨U, a, b, rfl⟩
      let V := h.base_open.functor.obj U
      have e : (Opens.map f.val.hom.base).obj V = U := Opens.map_functor_eq' _ h.base_open U
      let k := f.val.hom.c.app (op V)
      have : IsIso k := h.c_iso U
      have surj := (ConcreteCategory.bijective_of_isIso k).surjective
      obtain ⟨s, hs⟩ := surj (X.toSheafedSpace.presheaf.map (homOfLE e.le).op a)
      obtain ⟨t, ht⟩ := surj (X.toSheafedSpace.presheaf.map (homOfLE e.le).op b)
      refine ⟨sectionInequality V s t, ⟨V, s, t, rfl⟩, ?_⟩
      rw [preimage_sectionInequality]
      change sectionInequality _ (k s) (k t) = _
      rw [hs, ht]
      exact sectionInequality_transport e a b
    · rintro ⟨_, ⟨V, s, t, rfl⟩, rfl⟩
      exact ⟨_, _, _, (preimage_sectionInequality f V s t).symm⟩
  · rw [range_map_openImmersion]
    exact h.base_open.isOpen_range.preimage continuous_point

/-- The images of any open cover also cover the congruence space. -/
theorem cover {ι : Type*} (T : ι → PointedMonoidScheme.{u}) (j : ∀ i, T i ⟶ X)
    [∀ i, SheafedSpace.IsOpenImmersion (j i).val]
    (h : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (j i).val.hom.base)
    (p : CongruencePoint X) : ∃ i, p ∈ Set.range (map (j i)) := by
  obtain ⟨i, hi⟩ := h p.point
  exact ⟨i, (range_map_openImmersion (j i)).symm ▸
    (show p ∈ point ⁻¹' Set.range (j i).val.hom.base from hi)⟩

end OpenImmersions

section Affine

open PointedMonoidSpectrum CategoryTheory.Limits

variable {A : Type u} [CommMonoidWithZero A]

private noncomputable def evaluationCocone (p : PointedMonoidSpectrum A) :
    Cocone ((OpenNhds.inclusion (X := (affine A).toSheafedSpace.carrier) p).op ⋙
      (affine A).toSheafedSpace.presheaf) where
  pt := PointedCommMonCat.of (PrimeLocalization p)
  ι := { app := fun U => sectionEvaluation U.unop.1 ⟨p, U.unop.2⟩
         naturality := fun _ _ _ => rfl }

/-- Evaluation of germs in an affine scheme takes values in the prime localization. -/
noncomputable def affineStalkEvaluation (p : PointedMonoidSpectrum A) :
    localMonoid (affine A) p →*₀ PrimeLocalization p :=
  (pointedStalkCoconeIsColimit (affine A).toSheafedSpace.presheaf p).desc (evaluationCocone p)

theorem affineStalkEvaluation_germ (p : PointedMonoidSpectrum A)
    (U : Opens (PointedMonoidSpectrum A)) (hp : p ∈ U) (a : structureSections U) :
    affineStalkEvaluation p (pointedGerm (affine A).toSheafedSpace.presheaf U p hp a) =
      a.val ⟨p, hp⟩ := by
  let i : (OpenNhds (X := (affine A).toSheafedSpace.carrier) p)ᵒᵖ := op ⟨U, hp⟩
  exact congrArg (fun k : (affine A).toSheafedSpace.presheaf.obj (op U) →*₀
    PrimeLocalization p => k a)
    ((pointedStalkCoconeIsColimit (affine A).toSheafedSpace.presheaf p).fac (evaluationCocone p) i)

theorem affineStalkEvaluation_bijective (p : PointedMonoidSpectrum A) :
    Function.Bijective (affineStalkEvaluation p) := by
  let F := (affine A).toSheafedSpace.presheaf
  constructor
  · intro a b e
    obtain ⟨U, hx, s, rfl⟩ := (monoidPresheaf F).exists_germ_eq a
    obtain ⟨V, hy, t, rfl⟩ := (monoidPresheaf F).exists_germ_eq b
    change affineStalkEvaluation p (pointedGerm F U p hx s) =
      affineStalkEvaluation p (pointedGerm F V p hy t) at e
    rw [affineStalkEvaluation_germ, affineStalkEvaluation_germ] at e
    have eg : (structureSheaf A).presheaf.germ U p hx s =
        (structureSheaf A).presheaf.germ V p hy t := by
      apply structureSheaf_stalkToFiber_injective p
      exact (TopCat.stalkToFiber_germ (fractionPrelocal A).sheafify U p hx s).trans
        (e.trans (TopCat.stalkToFiber_germ (fractionPrelocal A).sheafify V p hy t).symm)
    obtain ⟨W, hW, i, j, eq⟩ := (structureSheaf A).presheaf.germ_eq p hx hy s t eg
    exact ((monoidPresheaf F).germ_res_apply i p hW s).symm.trans
      ((congrArg ((monoidPresheaf F).germ W p hW) eq).trans
        ((monoidPresheaf F).germ_res_apply j p hW t))
  · intro a
    obtain ⟨g, e⟩ := structureSheaf_stalkToFiber_surjective p a
    obtain ⟨U, hx, s, rfl⟩ := (structureSheaf A).presheaf.exists_germ_eq g
    refine ⟨pointedGerm F U p hx s, (affineStalkEvaluation_germ p U hx s).trans ?_⟩
    exact (TopCat.stalkToFiber_germ (fractionPrelocal A).sheafify U p hx s).symm.trans e

/-- The prime localization map with target the actual pointed stalk. -/
noncomputable def affineStalkLocalization (p : PointedMonoidSpectrum A) :
    p.primeComplement.LocalizationMap (localMonoid (affine A) p) :=
  (Localization.monoidOf p.primeComplement).ofMulEquivOfLocalizations
    (MulEquiv.ofBijective (affineStalkEvaluation p) (affineStalkEvaluation_bijective p)).symm

theorem affineStalkLocalization_apply (p : PointedMonoidSpectrum A) (a : A) :
    affineStalkLocalization p a =
      pointedGerm (affine A).toSheafedSpace.presheaf ⊤ p trivial (coefficientSection ⊤ a) := by
  apply (affineStalkEvaluation_bijective p).1
  rw [affineStalkEvaluation_germ]
  exact (MulEquiv.ofBijective (affineStalkEvaluation p)
    (affineStalkEvaluation_bijective p)).apply_symm_apply _

/-- Restriction from a supported stalk congruence to affine coordinates. -/
noncomputable def toAffine (q : CongruencePoint (affine A)) : PrimeCongruence A :=
  PrimeCongruence.comap (MonoidWithZeroHom.ofClass (affineStalkLocalization q.point)) q.prime

theorem affineStalkLocalization_isUnit (p : PointedMonoidSpectrum A) (a : A) :
    IsUnit (affineStalkLocalization p a) ↔ a ∉ p.asIdeal := by
  rw [affineStalkLocalization_apply]
  exact (isUnitAt_iff (affine A).toSheafedSpace ⊤ (coefficientSection ⊤ a) p trivial).symm.trans
    (coefficientSection_isUnitAt_iff ⊤ a p trivial)

theorem nullIdeal_toAffine (q : CongruencePoint (affine A)) :
    (toAffine q).nullIdeal = q.point := by
  apply PointedMonoidSpectrum.ext
  apply SetLike.ext
  intro a
  change q.prime.relation (affineStalkLocalization q.point a)
    (affineStalkLocalization q.point 0) ↔ _
  rw [map_zero, q.supported, affineStalkLocalization_isUnit, not_not]

theorem toAffine_bijective : Function.Bijective (toAffine (A := A)) := by
  constructor
  · rintro ⟨x, p, hp⟩ ⟨y, q, hq⟩ e
    have exy := (nullIdeal_toAffine ⟨x, p, hp⟩).symm.trans
      ((congrArg PrimeCongruence.nullIdeal e).trans (nullIdeal_toAffine ⟨y, q, hq⟩))
    change x = y at exy
    subst y
    have epq := (PrimeCongruence.isEmbedding_comap_localization
      (affineStalkLocalization x)).injective e
    cases epq
    rfl
  · intro q
    let x := q.nullIdeal
    let f := affineStalkLocalization x
    have hr : q ∈ Set.range (PrimeCongruence.comap (MonoidWithZeroHom.ofClass f)) := by
      rw [PrimeCongruence.range_comap_localization]
      exact fun s => s.property
    obtain ⟨p, hp⟩ := hr
    have coord (a b : A) : p.relation (f a) (f b) ↔ q.relation a b :=
      Iff.of_eq (congrArg (fun c => c.relation a b) hp)
    refine ⟨⟨x, p, ?_⟩, hp⟩
    intro z
    obtain ⟨⟨a, s⟩, eq⟩ := f.surj z
    have e0 : (0 : localMonoid (affine A) x) * f (1 : x.primeComplement) = f 0 := by simp
    have e := PrimeCongruence.localization_rel_iff f p s 1 a 0 eq e0
    change p.relation z 0 ↔ p.relation (f (a * _)) (f (0 * _)) at e
    simp only [OneMemClass.coe_one, mul_one, zero_mul] at e
    have eu : IsUnit z ↔ a ∉ x.asIdeal := by
      rw [← affineStalkLocalization_isUnit, ← eq, (Commute.all _ _).isUnit_mul_iff]
      exact (and_iff_left (f.map_units s)).symm
    exact e.trans ((coord a 0).trans (by change (a ∈ x.asIdeal) ↔ _; rw [eu, not_not]))

/-- Affine coordinates recover the topology's coefficient inequalities. -/
theorem preimage_inequality_toAffine (a b : A) :
    toAffine ⁻¹' PrimeCongruence.inequality a b =
      sectionInequality (X := affine A) ⊤ (coefficientSection ⊤ a) (coefficientSection ⊤ b) := by
  ext q
  change (¬ q.prime.relation (affineStalkLocalization q.point a)
    (affineStalkLocalization q.point b)) ↔ _
  rw [affineStalkLocalization_apply, affineStalkLocalization_apply]
  exact ⟨fun h => ⟨trivial, h⟩, fun ⟨_, h⟩ => h⟩

theorem continuous_toAffine : Continuous (toAffine (A := A)) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨⟨a,b⟩, rfl⟩
  rw [preimage_inequality_toAffine]
  exact isOpen_sectionInequality _ _ _

private theorem germ_mul_denominator (q : CongruencePoint (affine A))
    (U : Opens (PointedMonoidSpectrum A)) (h : q.point ∈ U) (s : structureSections U)
    (a b : A) (hb : b ∉ q.point.asIdeal)
    (he : s.val ⟨q.point, h⟩ = fractionAtPrime q.point a b hb) :
    pointedGerm (affine A).toSheafedSpace.presheaf U q.point h s *
      affineStalkLocalization q.point b = affineStalkLocalization q.point a := by
  apply (affineStalkEvaluation_bijective q.point).1
  rw [map_mul, affineStalkEvaluation_germ, affineStalkLocalization_apply,
    affineStalkLocalization_apply, affineStalkEvaluation_germ, affineStalkEvaluation_germ, he]
  exact (Localization.monoidOf q.point.primeComplement).mk'_spec a ⟨b, hb⟩

private theorem mem_sectionInequality_fractions (q : CongruencePoint (affine A))
    (U : Opens (PointedMonoidSpectrum A)) (h : q.point ∈ U) (s t : structureSections U)
    (a b c d : A) (hb : b ∉ q.point.asIdeal) (hd : d ∉ q.point.asIdeal)
    (hs : s.val ⟨q.point, h⟩ = fractionAtPrime q.point a b hb)
    (ht : t.val ⟨q.point, h⟩ = fractionAtPrime q.point c d hd) :
    q ∈ sectionInequality (X := affine A) U s t ↔
      toAffine q ∈ PrimeCongruence.inequality (a * d) (c * b) := by
  have e := PrimeCongruence.localization_rel_iff (affineStalkLocalization q.point) q.prime
    ⟨b, hb⟩ ⟨d, hd⟩ a c (germ_mul_denominator q U h s a b hb hs)
      (germ_mul_denominator q U h t c d hd ht)
  exact ⟨fun ⟨_, ne⟩ => (not_congr e).mp ne, fun ne => ⟨h, (not_congr e).mpr ne⟩⟩

/-- The stalk description is homeomorphic to the affine congruence space. -/
noncomputable def affineHomeomorph : CongruencePoint (affine A) ≃ₜ PrimeCongruence A := by
  let e := Equiv.ofBijective (toAffine (A := A)) toAffine_bijective
  refine ⟨e, continuous_toAffine, ?_⟩
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, s, t, rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let q := e.symm p
  have eq (z : PrimeCongruence A) : toAffine (e.symm z) = z := e.apply_symm_apply z
  have support (z : PrimeCongruence A) : (e.symm z).point = z.nullIdeal :=
    (nullIdeal_toAffine (e.symm z)).symm.trans (congrArg PrimeCongruence.nullIdeal (eq z))
  have hU : q.point ∈ U := hp.choose
  obtain ⟨V, hV, i, a, b, hb, hs⟩ := s.property ⟨q.point, hU⟩
  obtain ⟨W, hW, j, c, d, hd, ht⟩ := t.property ⟨q.point, hU⟩
  let N := PrimeCongruence.nullIdeal ⁻¹' ((V ⊓ W : Opens _) : Set (PointedMonoidSpectrum A)) ∩
    PrimeCongruence.inequality (a * d) (c * b)
  have hN : IsOpen N := ((V ⊓ W).isOpen.preimage PrimeCongruence.continuous_nullIdeal).inter
    (PrimeCongruence.isOpen_inequality _ _)
  have compare (r : CongruencePoint (affine A)) (v : r.point ∈ V) (w : r.point ∈ W) :=
    mem_sectionInequality_fractions r U (i.le v) s t a b c d (hb ⟨r.point, v⟩) (hd ⟨r.point, w⟩)
      (hs ⟨r.point, v⟩) (ht ⟨r.point, w⟩)
  have mem : p ∈ N := by
    constructor
    · change p.nullIdeal ∈ V ⊓ W
      rw [← support p]
      exact ⟨hV, hW⟩
    · rw [← eq p]
      exact (compare q hV hW).mp hp
  apply Filter.mem_of_superset (hN.mem_nhds mem)
  intro z hz
  have hz' : (e.symm z).point ∈ V ⊓ W := by rw [support z]; exact hz.1
  exact (compare (e.symm z) hz'.1 hz'.2).mpr ((eq z).symm ▸ hz.2)

/-- The affine homeomorphism intertwines scheme morphisms and contraction of relations. -/
theorem toAffine_map {B : Type u} [CommMonoidWithZero B] (f : A →*₀ B)
    (q : CongruencePoint (affine B)) :
    toAffine (map (affineMap f) q) = PrimeCongruence.comap f (toAffine q) := by
  let g := (affineMap f).val
  have coeff (a : A) : pointedStalkMap g q.point
      (affineStalkLocalization (g.hom.base q.point) a) = affineStalkLocalization q.point (f a) := by
    rw [affineStalkLocalization_apply, affineStalkLocalization_apply]
    apply (monoidStalkMap_germ g q.point ⊤ trivial (coefficientSection ⊤ a)).trans
    exact congrArg (pointedGerm (affine B).toSheafedSpace.presheaf ⊤ q.point trivial)
      (affineSectionMap_coefficient f ⊤ a)
  apply PrimeCongruence.ext
  intro a b
  change q.prime.relation (pointedStalkMap g q.point (affineStalkLocalization _ a))
    (pointedStalkMap g q.point (affineStalkLocalization _ b)) ↔ _
  rw [coeff, coeff]
  rfl

end Affine

end CongruencePoint
end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme.CongruencePoint

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Surjective maps of affine coordinates give closed embeddings of scheme congruence spaces. -/
theorem isClosedEmbedding_affineMap {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    (k : A →*₀ B) (hk : Function.Surjective k) : IsClosedEmbedding (map (affineMap k)) := by
  let a := affineHomeomorph (A := A)
  let b := affineHomeomorph (A := B)
  have e : map (affineMap k) = a.symm ∘ PrimeCongruence.comap k ∘ b := by
    funext q
    apply a.injective
    exact (toAffine_map k q).trans (a.apply_symm_apply _).symm
  rw [e]
  exact a.symm.isClosedEmbedding.comp
    ((PrimeCongruence.isClosedEmbedding_comap_of_surjective k hk).comp b.isClosedEmbedding)

private theorem chart_range {P U : PointedMonoidScheme.{u}} {f : X ⟶ Y} {j : U ⟶ Y}
    {l : P ⟶ X} {k : P ⟶ U} [SheafedSpace.IsOpenImmersion j.val] (sq : IsPullback l k f j) :
    Set.range (map l) = map f ⁻¹' Set.range (map j) := by
  have H := openPullback_properties sq
  have := H.1
  rw [range_map_openImmersion, range_map_openImmersion, H.2]
  rfl

private theorem chart_comm {P U : PointedMonoidScheme.{u}} {f : X ⟶ Y} {j : U ⟶ Y}
    {l : P ⟶ X} {k : P ⟶ U} (sq : IsPullback l k f j) (p : CongruencePoint P) :
    map f (map l p) = map j (map k p) :=
  (map_comp l f p).symm.trans ((congrArg (fun m : P ⟶ Y => map m p) sq.w).trans (map_comp k j p))

/-- Pulling back the image of any set to an open chart gives its image on that chart. -/
theorem chart_preimage_image {P U : PointedMonoidScheme.{u}} {f : X ⟶ Y} {j : U ⟶ Y}
    {l : P ⟶ X} {k : P ⟶ U} [SheafedSpace.IsOpenImmersion j.val] (sq : IsPullback l k f j)
    (F : Set (CongruencePoint X)) : map j ⁻¹' (map f '' F) = map k '' (map l ⁻¹' F) := by
  ext p
  constructor
  · rintro ⟨q, hq, eq⟩
    have h : q ∈ Set.range (map l) := by rw [chart_range sq]; exact ⟨p, eq.symm⟩
    obtain ⟨s, rfl⟩ := h
    exact ⟨s, hq, (isOpenEmbedding_map j).injective ((chart_comm sq s).symm.trans eq)⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨map l s, hs, chart_comm sq s⟩

/-- Closed immersions induce closed embeddings on congruence spaces over arbitrary targets. -/
theorem isClosedEmbedding_map {f : X ⟶ Y} (hf : IsClosedImmersion f) :
    IsClosedEmbedding (map f) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_map f)
  · intro p q eq
    obtain ⟨A, j, hj, hy⟩ := exists_affineChart Y (map f p).point
    obtain ⟨B, k, l, hk, sq⟩ := hf A j hj
    have hr : map f p ∈ Set.range (map j) := by rw [range_map_openImmersion]; exact hy
    have hp : p ∈ Set.range (map l) := by rw [chart_range sq]; exact hr
    have hq : q ∈ Set.range (map l) := by
      rw [chart_range sq]
      change map f q ∈ Set.range (map j)
      exact eq ▸ hr
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    have est := (isOpenEmbedding_map j).injective
      ((chart_comm sq s).symm.trans (eq.trans (chart_comm sq t)))
    exact congrArg (map l) ((isClosedEmbedding_affineMap k hk).injective est)
  · intro F hF
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨A, j, hj, hy⟩ := exists_affineChart Y p.point
    obtain ⟨B, k, l, hk, sq⟩ := hf A j hj
    have hr : p ∈ Set.range (map j) := by rw [range_map_openImmersion]; exact hy
    obtain ⟨y, rfl⟩ := hr
    let W := map j ⁻¹' (map f '' F)ᶜ
    have hW : IsOpen W := by
      change IsOpen ((map j ⁻¹' (map f '' F))ᶜ)
      rw [chart_preimage_image sq]
      exact ((isClosedEmbedding_affineMap k hk).isClosedMap _
        (hF.preimage (continuous_map l))).isOpen_compl
    have hop := (isOpenEmbedding_map j).isOpenMap W hW
    apply Filter.mem_of_superset (hop.mem_nhds (show map j y ∈ map j '' W from ⟨y, hp, rfl⟩))
    exact Set.image_preimage_subset _ _

end NagataVerification.PointedMonoidScheme.CongruencePoint
