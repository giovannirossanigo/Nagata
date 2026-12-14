import NagataVerification.Corollary4_10Extension
import NagataVerification.Remark3_11
import NagataVerification.Proposition4_3Boundary

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! # Lemma 4.13 — valuation squares starting in the boundary complement -/

namespace NagataVerification.PointedMonoidScheme

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace PointedMonoidSpectrum
universe u
variable {S Y C H X : PointedMonoidScheme.{u}}

/-- The restricted existence test asks for a lift when the generic arrow
lands in the specified open of the source. -/
def HasValuativeExistenceOn (f : Y ⟶ S) (U : Opens Y.toSheafedSpace) : Prop :=
  ∀ (R K : Type u) [CommMonoidWithZero R] [CommGroupWithZero K]
    (e : R →*₀ K), IsValuationIn e → ∀ (b : affine R ⟶ S) (a : affine K ⟶ Y),
    a.val.hom.base maximalPoint ∈ U → a ≫ f = affineMap e ≫ b →
      ∃ l : affine R ⟶ Y, l ≫ f = b ∧ affineMap e ≫ l = a

theorem HasValuativeExistence.onOpen {f : Y ⟶ S} (h : HasValuativeExistence f)
    (U : Opens Y.toSheafedSpace) : HasValuativeExistenceOn f U :=
  fun R K _ _ e hv b a _ w => h R K e hv b a w

namespace CongruencePoint

/-- A specialization of global congruence points is represented in an affine
neighborhood of its target by a valuation monoid. The generic ordinary point
and the special congruence point have the indicated images. -/
theorem exists_valuation_of_specializes {x y : CongruencePoint C} (spec : x ⤳ y) :
    ∃ (K : Type u) (_ : CommGroupWithZero K) (V : ValuationSubmonoid K)
      (a : affine K ⟶ C) (b : affine V.carrier ⟶ C) (s : CongruencePoint (affine V.carrier)),
      affineMap V.inclusion ≫ b = a ∧ a.val.hom.base maximalPoint = x.point ∧ map b s = y := by
  obtain ⟨A, j, hj, hy⟩ := exists_affineChart C y.point
  have yr : y ∈ Set.range (map j) := by rw [range_map_openImmersion]; exact hy
  obtain ⟨y', rfl⟩ := yr
  have xr := (specializes_iff_forall_open.mp spec) _ (isOpenEmbedding_map j).isOpen_range
    (Set.mem_range_self y')
  obtain ⟨x', rfl⟩ := xr
  have localSpec := (isOpenEmbedding_map j).isInducing.specializes_iff.mp spec
  let c := toAffine x'
  have : Nontrivial c.relation.Quotient := c.quotient_cancellative.1
  have : IsCancelMulZero c.relation.Quotient := c.quotient_cancellative.2
  let K := PointedFractionGroup c.relation.Quotient
  let k := (pointedFractionGroupMap c.relation.Quotient).comp (congruenceQuotientMap c.relation)
  have ker (a b : A) : k a = k b ↔ c.relation a b :=
    (pointedFractionGroupMap_injective _).eq_iff.trans (congruenceQuotientMap_eq_iff _ a b)
  have spec' := localSpec.map (continuous_toAffine (A := A))
  rw [PrimeCongruence.specializes_iff] at spec'
  obtain ⟨V, v, s, hv, hs, _⟩ := exists_valuation_realizing_specialization k (toAffine y')
    (fun a b eq => spec' ((ker a b).mp eq))
  let z := (affineHomeomorph (A := V.carrier)).symm s
  have sy : map (affineMap v) z = y' := by
    apply toAffine_bijective.1
    exact (toAffine_map v z).trans
      ((congrArg (PrimeCongruence.comap v) (affineHomeomorph.apply_symm_apply s)).trans hs)
  have sx : (affineMap k).val.hom.base maximalPoint = x'.point := by
    rw [← nullIdeal_toAffine x']
    apply PointedMonoidSpectrum.ext
    apply SetLike.ext
    intro t
    change ¬ IsUnit (k t) ↔ c.relation t 0
    rw [isUnit_iff_ne_zero, not_not, ← ker, map_zero]
  have av : affineMap V.inclusion ≫ affineMap v = affineMap k :=
    (Subtype.ext (affineSheafedSpaceMap_comp v V.inclusion)).symm.trans (congrArg affineMap hv)
  refine ⟨K, inferInstance, V, affineMap k ≫ j, affineMap v ≫ j, z, ?_, ?_, ?_⟩
  · rw [← Category.assoc, av]
  · exact congrArg j.val.hom.base sx
  · rw [map_comp, sy]

end CongruencePoint

open CongruencePoint

/-- A proper map from an open of a separated model fills the whole model if
every congruence point specializes from that open along a generic point
for which the original restricted valuative test supplies an extension. -/
theorem isIso_of_generalizations_and_valuative_lifts {f : Y ⟶ S}
    (U : Opens Y.toSheafedSpace) (h : HasValuativeExistenceOn f U)
    (o : H ⟶ C) [ho : SheafedSpace.IsOpenImmersion o.val] (p : H ⟶ Y)
    (hp : IsProper p) (g : C ⟶ S) (hg : IsSeparated g) (over : o ≫ g = p ≫ f)
    (generizes : ∀ y : CongruencePoint C, ∃ x : CongruencePoint H,
      (map p x).point ∈ U ∧ map o x ⤳ y) : IsIso o := by
  have surj : Function.Surjective o.val.hom.base := by
    intro y
    obtain ⟨x, hx, spec⟩ := generizes (ofPoint y)
    obtain ⟨K, instK, V, a, b, z, w, gen, spec'⟩ := exists_valuation_of_specializes spec
    have hit : a.val.hom.base maximalPoint ∈ Set.range o.val.hom.base := gen ▸ ⟨x.point, rfl⟩
    obtain ⟨a', ea⟩ := affine_factors_open a o hit
    have ap : a'.val.hom.base maximalPoint = x.point :=
      ho.base_open.injective ((congrArg (fun m => m.val.hom.base maximalPoint) ea).trans gen)
    have au : (a' ≫ p).val.hom.base maximalPoint ∈ U := by
      exact (congrArg p.val.hom.base ap).symm ▸ hx
    have triangle : (a' ≫ p) ≫ f = affineMap V.inclusion ≫ b ≫ g := by
      rw [Category.assoc, ← over, ← Category.assoc, ea, ← w, Category.assoc]
    obtain ⟨q, qf, eq⟩ := h V.carrier K V.inclusion V.isValuationIn (b ≫ g) (a' ≫ p) au triangle
    obtain ⟨r, rp, er⟩ := hp.2.2.hasValuativeExistence _ _ V.inclusion V.isValuationIn q a' eq.symm
    have rb : r ≫ o = b := hg.hasValuativeUniqueness _ _ V.inclusion V.isValuationIn _ _
      (by rw [Category.assoc, over, ← Category.assoc, rp, qf])
      (by rw [← Category.assoc, er, ea, w])
    exact ⟨r.val.hom.base z.point, (congrArg (fun m => m.val.hom.base z.point) rb).trans
      (congrArg CongruencePoint.point spec')⟩
  have : Epi o.val.hom.base := (TopCat.epi_iff_surjective _).mpr surj
  have : IsIso o.val := SheafedSpace.IsOpenImmersion.to_iso o.val
  let e := isoOfSheafedSpaceIso (X := H) (Y := C) (asIso o.val)
  have eq : e.hom = o := Subtype.ext rfl
  rw [← eq]
  infer_instance

/-- Filling a proper model of a chart. The open common to the two models
has cancellable boundary on the proper side, while the given open in the
target has cancellable boundary along the chart. -/
theorem isIso_of_cancellable_boundary_and_proper_extension {f : Y ⟶ S}
    (U : Opens Y.toSheafedSpace) (boundary : HasCancellableBoundary Y U)
    (h : HasValuativeExistenceOn f U)
    (a : X ⟶ Y) [SheafedSpace.IsOpenImmersion a.val]
    (j : X ⟶ H) (o : H ⟶ C) [SheafedSpace.IsOpenImmersion o.val]
    (p : H ⟶ Y) (hp : IsProper p) (g : C ⟶ S) (hg : IsSeparated g)
    (over : o ≫ g = p ≫ f) (jp : j ≫ p = a)
    [jo : SheafedSpace.IsOpenImmersion (j ≫ o).val]
    (bh : HasCancellableBoundary C ⟨_, jo.base_open.isOpen_range⟩) : IsIso o := by
  apply isIso_of_generalizations_and_valuative_lifts U h o p hp g hg over
  intro y
  obtain ⟨q, hq, spec⟩ := bh.exists_generalization y
  have rq : q ∈ Set.range (map (j ≫ o)) := by
    rw [range_map_openImmersion]
    exact hq
  obtain ⟨z, rfl⟩ := rq
  obtain ⟨z', hz', zz⟩ := (boundary.extend_open a).exists_generalization z
  have hit : (map p (map j z')).point ∈ U := by
    rw [← map_comp, jp]
    exact hz'
  refine ⟨map j z', hit, ?_⟩
  rw [← map_comp]
  exact (zz.map (continuous_map (j ≫ o))).trans spec

/-- A cover by charts that extend through proper schemes over the base
suffices for the full valuative existence criterion. -/
theorem valuativeExistence_of_chart_extensions (f : Y ⟶ S)
    (localExt : ∀ y : Y.toSheafedSpace, ∃ (X C : PointedMonoidScheme.{u})
      (i : X ⟶ Y) (j : X ⟶ C) (p : C ⟶ Y),
      SheafedSpace.IsOpenImmersion i.val ∧ y ∈ Set.range i.val.hom.base ∧
      j ≫ p = i ∧ IsProper (p ≫ f)) : HasValuativeExistence f := by
  intro R K _ _ e hv b a w
  obtain ⟨X, C, i, j, p, hi, hit, ji, proper⟩ := localExt (a.val.hom.base maximalPoint)
  obtain ⟨a', ea⟩ := affine_factors_open a i hit
  have triangle : (a' ≫ j) ≫ (p ≫ f) = affineMap e ≫ b := by
    rw [Category.assoc, ← Category.assoc j p, ji, ← Category.assoc, ea, w]
  obtain ⟨r, rf, er⟩ := proper.2.2.hasValuativeExistence _ _ e hv b (a' ≫ j) triangle
  exact ⟨r ≫ p, by rw [Category.assoc, rf], by rw [← Category.assoc, er, Category.assoc, ji, ea]⟩

/-- A modification extending an affine chart yields a model proper over the
base on which the chart has the prescribed map to the original source. -/
theorem exists_proper_chart_model_of_modification
    {A : Type u} [CommMonoidWithZero A] {H C C' Y S : PointedMonoidScheme.{u}}
    {f : Y ⟶ S} (U : Opens Y.toSheafedSpace) (boundary : HasCancellableBoundary Y U)
    (test : HasValuativeExistenceOn f U)
    (i : affine A ⟶ Y) [SheafedSpace.IsOpenImmersion i.val]
    (b : affine A ⟶ C) [hb : SheafedSpace.IsOpenImmersion b.val]
    (q : C ⟶ S) (proper : IsProper q)
    (bound : HasCancellableBoundary C ⟨_, hb.base_open.isOpen_range⟩)
    (m : C' ⟶ C) (hm : IsModificationPreserving ⟨_, hb.base_open.isOpen_range⟩ m)
    (j : affine A ⟶ H) (o : H ⟶ C') [SheafedSpace.IsOpenImmersion o.val]
    (p : H ⟶ Y) (hp : IsProper p)
    (sq : IsPullback j (𝟙 _) p i) (above : IsPullback (j ≫ o) (𝟙 _) m b)
    (over : o ≫ m ≫ q = p ≫ f) :
    ∃ (t : affine A ⟶ C') (s : C' ⟶ Y), t ≫ s = i ∧ IsProper (s ≫ f) := by
  have jp : j ≫ p = i := sq.w.trans (Category.id_comp _)
  obtain ⟨jo, range⟩ := openPullback_properties above
  let W : Opens C.toSheafedSpace := ⟨_, hb.base_open.isOpen_range⟩
  have opEq : (⟨Set.range (j ≫ o).val.hom.base, jo.base_open.isOpen_range⟩ :
      Opens C'.toSheafedSpace) = (Opens.map m.val.hom.base).obj W := SetLike.ext' range
  have work := hm.hasCancellableBoundary bound
  have pr := hm.proper_and_isoOver.1.comp proper
  have : IsIso o := isIso_of_cancellable_boundary_and_proper_extension U boundary test i j o p hp
    (m ≫ q) pr.1 over jp (opEq.symm ▸ work)
  refine ⟨j ≫ o, inv o ≫ p, by simp [jp], ?_⟩
  have eq : (inv o ≫ p) ≫ f = m ≫ q := by
    rw [Category.assoc, ← over, IsIso.inv_hom_id_assoc]
  exact eq.symm ▸ pr

/-- For an open immersion, membership of the generic point is equivalent to
supplying the generic morphism into the open, as in the valuative square. -/
theorem valuativeExistenceOn_iff_open_squares (f : Y ⟶ S) (o : X ⟶ Y)
    [ho : SheafedSpace.IsOpenImmersion o.val] :
    HasValuativeExistenceOn f ⟨_, ho.base_open.isOpen_range⟩ ↔
      ∀ (R K : Type u) [CommMonoidWithZero R] [CommGroupWithZero K]
        (e : R →*₀ K), IsValuationIn e → ∀ (b : affine R ⟶ S) (a : affine K ⟶ X),
        (a ≫ o) ≫ f = affineMap e ≫ b →
        ∃ l : affine R ⟶ Y, l ≫ f = b ∧ affineMap e ≫ l = a ≫ o := by
  constructor
  · intro test R K _ _ e hv b a w
    exact test R K e hv b (a ≫ o) ⟨_, rfl⟩ w
  · intro test R K _ _ e hv b a hit w
    obtain ⟨a', ea⟩ := affine_factors_open a o hit
    rw [← ea] at w ⊢
    exact test R K e hv b a' w

/-- Lemma 4.13. Over a quasi-compact quasi-separated base, a separated morphism
of finite type is proper exactly when all valuation squares with generic
point in the complement of a locally cancellable boundary admit a lift. -/
theorem isProper_iff_valuativeExistenceOn (f : Y ⟶ S) (sep : IsSeparated f)
    (ft : OfFiniteType f) (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S)
    (U : Opens Y.toSheafedSpace) (boundary : HasCancellableBoundary Y U) :
    IsProper f ↔ HasValuativeExistenceOn f U := by
  refine ⟨fun proper => proper.2.2.hasValuativeExistence.onOpen U, fun test => ?_⟩
  apply (isProper_iff_valuativeExistence_of_separated sep ft).mpr
  apply valuativeExistence_of_chart_extensions
  intro y
  obtain ⟨A, i, hi, hit⟩ := exists_affineChart Y y
  obtain ⟨C, b, q, hb, fac, hq, _, bound⟩ := affine_compactification_with_cancellable_boundary
    (i ≫ f) (isAffine_affine A) ((IsOpenImmersion.locallyOfFiniteType i hi).comp ft.1) c qs
  obtain ⟨C', m, H, j, o, p, hm, ho, hp, sq, above, over, _⟩ := exists_proper_extension f q sep ft hq c qs
    i b (affineSpectrum_isCompact (B := A)) fac.symm
  have : SheafedSpace.IsOpenImmersion o.val := ho
  obtain ⟨t, s, ts, proper⟩ := exists_proper_chart_model_of_modification U boundary test
    i b q hq bound m hm j o p hp sq above over.symm
  exact ⟨_, C', i, t, s, hi, hit, ts, proper⟩

end NagataVerification.PointedMonoidScheme
