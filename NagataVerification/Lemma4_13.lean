import NagataVerification.Definition4_2
import NagataVerification.Construction2_20Localization
import NagataVerification.Construction2_20Gluing

set_option linter.style.header false

/-! # Lemma 4.13 — affine charts of a strict transform under a Rees blowup

STATUS: The base-changed Rees charts admit the prescribed coordinate
quotients, and the resulting closed immersions realize the indicated
schematic images. Schematic density persists up a finite tower preserving
the open. The comparison from the blowup of an extended family to the
base-changed original blowup is a closed immersion over arbitrary affines.
Global descent is in Lemma4_13Global.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {A B : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]

private abbrev chart (S : Set A) (a : S) :=
  blowupChart (Localization.Away.monoidOf (a : A)) ⟨a, Submonoid.mem_powers _⟩ S

private abbrev coeff (S : Set A) (a : S) :=
  blowupChartCoefficientMap (Localization.Away.monoidOf (a : A)) ⟨a, Submonoid.mem_powers _⟩ S

private abbrev imageIndex (k : A →*₀ B) {S : Set A} (a : S) : k '' S := ⟨k a, a, a.property, rfl⟩

/-- The canonical map from the base change of a Rees chart to the chart of the
extended ideal is surjective on coordinates, even in the presence of zero divisors. -/
theorem exists_surjective_blowupChart_baseChange (k : A →*₀ B) (S : Set A) (a : S) :
    ∃ q : pointedPushout k (coeff S a) →*₀ chart (k '' S) (imageIndex k a),
      Function.Surjective q ∧ q.comp (pointedPushoutInl _ _) = coeff (k '' S) (imageIndex k a) ∧
      ∀ t : S, q (pointedPushoutInr _ _ (blowupChartRatio S a t)) =
        blowupChartRatio (k '' S) (imageIndex k a) (imageIndex k t) := by
  let T := k '' S
  let b := imageIndex k a
  let c := coeff T b
  have reg : IsLeftRegular (c (k a)) :=
    fun _ _ h => blowupChart_generator_cancellable _ _ _ _ _ h
  have dvd (x : A) (hx : x ∈ S) : c (k a) ∣ c (k x) :=
    ⟨blowupChartRatio T b (imageIndex k ⟨x, hx⟩),
      (blowupChartRatio_spec T b (imageIndex k (⟨x, hx⟩ : S))).symm⟩
  obtain ⟨v, hv, _⟩ :=
    blowupChart_existsUnique_lift (a : A) (Localization.Away.monoidOf (a : A)) S (c.comp k) reg dvd
  let q := pointedPushoutDesc k (coeff S a) c v hv.symm
  have ql : q.comp (pointedPushoutInl k (coeff S a)) = c := pointedPushoutDesc_inl _ _ _ _ _
  have qr : q.comp (pointedPushoutInr k (coeff S a)) = v := pointedPushoutDesc_inr _ _ _ _ _
  have hrat (t : S) : q (pointedPushoutInr _ _ (blowupChartRatio S a t)) =
      blowupChartRatio T b (imageIndex k t) := by
    apply (DFunLike.congr_fun qr (blowupChartRatio S a t)).trans
    apply reg
    change c (k a) * v (blowupChartRatio S a t) = c (k a) * blowupChartRatio T b (imageIndex k t)
    rw [blowupChartRatio_spec T b (imageIndex k t),
      ← show v (coeff S a a) = c (k a) from DFunLike.congr_fun hv (a : A),
      ← map_mul, blowupChartRatio_spec]
    exact DFunLike.congr_fun hv (t : A)
  refine ⟨q, ?_, ql, hrat⟩
  apply (MonoidHom.mrange_eq_top (f := q.toMonoidHom)).mp
  apply top_unique
  rw [← blowupChart_generators T b]
  apply Submonoid.closure_le.mpr
  rintro x (⟨z, rfl⟩ | ⟨t, rfl⟩)
  · exact ⟨_, DFunLike.congr_fun ql z⟩
  · obtain ⟨z, hz, eq⟩ := t.property
    have id : imageIndex k (⟨z, hz⟩ : S) = t := Subtype.ext eq
    exact ⟨pointedPushoutInr k (coeff S a) (blowupChartRatio S a ⟨z, hz⟩), id ▸ hrat ⟨z, hz⟩⟩

/-- Inclusion of the Rees fraction chart in its ambient principal localization. -/
def blowupChartInLocalization (S : Set A) (a : S) : chart S a →*₀ Localization.Away (a : A) where
  toFun := Subtype.val
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- An injective map of affine coordinate monoids induces an injection on
sections over every open of the target affine scheme. -/
theorem injectiveOnSections_affineMap_of_injective (f : A →*₀ B) (hf : Function.Injective f) :
    InjectiveOnSections (affineMap f) := by
  apply injectiveOnSections_of_injective_globalCoefficients (affineMap f)
    (affineSpectrum_isCompact (B := B))
  intro x y eq
  apply hf
  apply coefficientSection_top_bijective.injective
  exact (affineSectionMap_coefficient f ⊤ x).symm.trans
    (eq.trans (affineSectionMap_coefficient f ⊤ y))

/-- The image of a schematically dominant test over B[(k a)⁻¹] in the
base-changed blowup chart is exactly the chart of the blowup on B. -/
theorem schematicImage_blowupChart_baseChange (k : A →*₀ B) (S : Set A) (a : S)
    {W : PointedMonoidScheme.{u}} (w : W ⟶ affine (Localization.Away (k a)))
    (hw : InjectiveOnSections w) :
    ∃ (q : pointedPushout k (coeff S a) →*₀ chart (k '' S) (imageIndex k a))
      (l : W ⟶ affine (chart (k '' S) (imageIndex k a))),
      Function.Surjective q ∧ q.comp (pointedPushoutInl _ _) = coeff (k '' S) (imageIndex k a) ∧
      (∀ t : S, q (pointedPushoutInr _ _ (blowupChartRatio S a t)) =
        blowupChartRatio (k '' S) (imageIndex k a) (imageIndex k t)) ∧
      l = w ≫ affineMap (blowupChartInLocalization (k '' S) (imageIndex k a)) ∧
      IsSchematicImage (l ≫ affineMap q) l (affineMap q) := by
  obtain ⟨q, hq, over, ratios⟩ := exists_surjective_blowupChart_baseChange k S a
  let inc := blowupChartInLocalization (k '' S) (imageIndex k a)
  have dense := hw.comp (injectiveOnSections_affineMap_of_injective inc Subtype.val_injective)
  exact ⟨q, _, hq, over, ratios, rfl,
    dense.isSchematicImage (affineMap q) (affineMap_isClosedImmersion q hq)⟩

private theorem dense_lift_from_charts {U X Y : PointedMonoidScheme.{u}} (f : X ⟶ Y)
    (o : U ⟶ Y) (j : U ⟶ X) (above : IsPullback j (𝟙 _) f o) (dense : InjectiveOnSections o)
    {ι : Type u} {V K : ι → PointedMonoidScheme.{u}} (v : ∀ i, V i ⟶ X)
    [hv : ∀ i, SheafedSpace.IsOpenImmersion (v i).val]
    (cover : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (v i).val.hom.base)
    (s : ∀ i, K i ⟶ V i) (hs : ∀ i, InjectiveOnSections (s i))
    (hopen : ∀ i, SheafedSpace.IsOpenImmersion (s i ≫ v i ≫ f).val) : InjectiveOnSections j := by
  let d := fun i => s i ≫ v i ≫ f
  have (i : ι) : SheafedSpace.IsOpenImmersion (d i).val := hopen i
  let a := fun i => openBaseChangeFst o (d i)
  let b := fun i => openBaseChangeSnd o (d i)
  have square i : IsPullback (a i) (b i) o (d i) := openBaseChange_isPullback o (d i)
  apply injectiveOnSections_of_open_cover j v cover a (fun i => b i ≫ s i) _
    (fun i => (dense.restrict_open (square i)).comp (hs i))
  intro i
  have e : ((b i ≫ s i) ≫ v i) ≫ f = a i ≫ o := by
    simpa only [d, Category.assoc] using (square i).w.symm
  obtain ⟨r, rj, ra⟩ := above.exists_lift _ _ e
  rw [Category.comp_id] at ra
  exact ra ▸ rj

/-- A schematically dense open that lifts isomorphically through a Rees
blowup remains schematically dense there. On every chart the localization
at its distinguished coefficient embeds the chart coordinates. -/
theorem injectiveOnSections_blowup {U Y : PointedMonoidScheme.{u}} {I : IdealSheaf Y}
    (D : AffineBlowupCover I) (o : U ⟶ Y) (j : U ⟶ D.blowup)
    (above : IsPullback j (𝟙 _) D.blowupMap o) (dense : InjectiveOnSections o) :
    InjectiveOnSections j := by
  let ι := Σ i : D.index, D.generators i
  let v := fun ij : ι => affineBaseBlowupChart (D.generators ij.1) ij.2 ≫ D.inclusion ij.1
  have (ij : ι) : SheafedSpace.IsOpenImmersion (v ij).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion
      ((affineBaseBlowupChart _ _).val ≫ (D.inclusion ij.1).val))
  have cover (x : D.blowup.toSheafedSpace) : ∃ ij, x ∈ Set.range (v ij).val.hom.base := by
    obtain ⟨i, p, ep⟩ := D.inclusion_covers x
    obtain ⟨a, t, et⟩ := affineBaseBlowupChart_cover (D.generators i) p
    exact ⟨⟨i, a⟩, t,(congrArg (D.inclusion i).val.hom.base et).trans ep⟩
  let s := fun ij : ι => affineMap (blowupChartInLocalization (D.generators ij.1) ij.2)
  apply dense_lift_from_charts D.blowupMap o j above dense v cover s
    (fun _ => injectiveOnSections_affineMap_of_injective _ Subtype.val_injective)
  intro ⟨i, a⟩
  let t := MonoidWithZeroHom.ofClass (Localization.Away.monoidOf (a : D.coord i))
  have eq : s ⟨i, a⟩ ≫ v ⟨i, a⟩ ≫ D.blowupMap = affineMap t ≫ D.incl i := by
    change s ⟨i, a⟩ ≫ (affineBaseBlowupChart _ a ≫ D.inclusion i) ≫ D.blowupMap = _
    rw [Category.assoc, D.inclusion_over]
    change s ⟨i, a⟩ ≫ affineBaseBlowupChart _ a ≫ affineBaseBlowupMap _ ≫ D.incl i = _
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ D.incl i) (affineBaseBlowupPrincipalSection_over (D.generators i) a)
  rw [eq]
  have : SheafedSpace.IsOpenImmersion (affineMap t).val :=
    principalLocalization_isOpenImmersion _ (Localization.Away.monoidOf (a : D.coord i))
  exact inferInstanceAs (SheafedSpace.IsOpenImmersion ((affineMap t).val ≫ (D.incl i).val))

/-- A schematically dense open stays schematically dense after every finite
tower of blowups used in Lemma 4.13. -/
theorem IsModificationPreserving.exists_schematicallyDense_lift {Y Z : PointedMonoidScheme.{u}}
    {W : TopologicalSpace.Opens Y.toSheafedSpace} {p : Z ⟶ Y} (h : IsModificationPreserving W p)
    (dense : InjectiveOnSections (Y.ofRestrict W)) :
    ∃ j : Y.restrict W ⟶ Z, IsPullback j (𝟙 _) p (Y.ofRestrict W) ∧ IsSchematicallyDense j := by
  induction h with
  | id => exact ⟨_, IsPullback.id_vert _, ⟨ofRestrict_isOpenImmersion Y W, dense⟩⟩
  | @blowup T q prev I D fin unit ih =>
    obtain ⟨j, sq, hj⟩ := ih
    have : SheafedSpace.IsOpenImmersion j.val := hj.1
    have sub : Set.range j.val.hom.base ⊆ I.unitLocus := by
      rw [(openPullback_properties sq).2]
      rintro z ⟨w, hw⟩
      apply unit
      change q.val.hom.base z ∈ W
      exact hw ▸ w.property
    obtain ⟨k, above⟩ :=
      D.isPullback_of_invertible j (I.isInvertible_extend_of_range_unitLocus j sub)
    exact ⟨k, by simpa only [Category.id_comp] using above.paste_vert sq,
      (openPullback_properties above).1, injectiveOnSections_blowup D j k above hj.2⟩
  | @iso T P q prev e ih =>
    obtain ⟨j, sq, hj⟩ := ih
    have step : IsPullback (j ≫ e.inv) (𝟙 _) e.hom j := by
      apply IsPullback.of_vert_isIso
      constructor
      simp
    have : SheafedSpace.IsOpenImmersion j.val := hj.1
    exact ⟨j ≫ e.inv, by simpa only [Category.id_comp] using step.paste_vert sq,
      (openPullback_properties step).1, hj.2.comp (injectiveOnSections_of_isIso e.inv)⟩

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem chart_affineMap_comp {C : Type u} [CommMonoidWithZero C]
    (k : A →*₀ B) (l : B →*₀ C) : affineMap (l.comp k) = affineMap l ≫ affineMap k :=
  Subtype.ext (affineSheafedSpaceMap_comp _ _)

private noncomputable def chartQuotient (k : A →*₀ B) (S : Set A) (a : S) :
    pointedPushout k (coeff S a) →*₀ chart (k '' S) (imageIndex k a) :=
  (exists_surjective_blowupChart_baseChange k S a).choose

private theorem chartQuotient_coeff (k : A →*₀ B) (S : Set A) (a : S) :
    (chartQuotient k S a).comp (pointedPushoutInl k (coeff S a)) =
      coeff (k '' S) (imageIndex k a) :=
  (exists_surjective_blowupChart_baseChange k S a).choose_spec.2.1

private noncomputable abbrev chartTransport (k : A →*₀ B) (S : Set A) (a : S) :=
  (chartQuotient k S a).comp (pointedPushoutInr k (coeff S a))

private theorem chartTransport_over (k : A →*₀ B) (S : Set A) (a : S) :
    (chartTransport k S a).comp (coeff S a) = (coeff (k '' S) (imageIndex k a)).comp k := by
  rw [← chartQuotient_coeff k S a, chartTransport, MonoidWithZeroHom.comp_assoc,
    ← pointedPushout_comm, MonoidWithZeroHom.comp_assoc]

private theorem chartTransport_ratio (k : A →*₀ B) (S : Set A) (a t : S) :
    chartTransport k S a (blowupChartRatio S a t) =
      blowupChartRatio (k '' S) (imageIndex k a) (imageIndex k t) :=
  (exists_surjective_blowupChart_baseChange k S a).choose_spec.2.2 t

private theorem chartTransport_map (k : A →*₀ B) (S : Set A) (a : S) :
    affineBaseBlowupChart (k '' S) (imageIndex k a) ≫ affineBaseBlowupMapOfImage S k =
      affineMap (chartTransport k S a) ≫ affineBaseBlowupChart S a := by
  let T := k '' S
  let b := imageIndex k a
  let c := coeff T b
  let φ := c.comp k
  have reg : IsLeftRegular (φ a) :=
    fun _ _ H => blowupChart_generator_cancellable _ _ _ _ _ H
  have dvd (s : A) (hs : s ∈ S) : φ a ∣ φ s :=
    ⟨blowupChartRatio T b (imageIndex k ⟨s, hs⟩),
      (blowupChartRatio_spec T b (imageIndex k (⟨s, hs⟩ : S))).symm⟩
  apply (affineBaseBlowup_existsUnique_lift S a φ reg dvd).unique
  · rw [Category.assoc, affineBaseBlowupMapOfImage_over,
      ← Category.assoc, affineBaseBlowupChart_over]
    exact (chart_affineMap_comp k c).symm
  · rw [Category.assoc, affineBaseBlowupChart_over, ← chart_affineMap_comp, chartTransport_over]

private theorem away_range {M : Type u} [CommMonoidWithZero M] (z : M) :
    Set.range (affineMap (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf z))).val.hom.base =
      basicOpen z := principalLocalization_range z (Localization.Away.monoidOf z)

private theorem chart_overlap_range (S : Set A) (a t : S) :
    (affineBaseBlowupChart S a).val.hom.base ⁻¹'
      Set.range (affineBaseBlowupChart S t).val.hom.base = basicOpen (blowupChartRatio S a t) := by
  have h := @openPullback_properties _ _ _ _ _ (affineBaseBlowupChart S t) _ _
    (affineBaseBlowupChart_isOpenImmersion S t) (blowupChart_isPullback_overlap S a t)
  exact h.2.symm.trans (away_range (blowupChartRatio S a t))

private theorem chartTransport_range (k : A →*₀ B) (S : Set A) (a : S) :
    Set.range (affineBaseBlowupChart (k '' S) (imageIndex k a)).val.hom.base =
      (affineBaseBlowupMapOfImage S k).val.hom.base ⁻¹'
        Set.range (affineBaseBlowupChart S a).val.hom.base := by
  ext x
  obtain ⟨b', p, rfl⟩ := affineBaseBlowupChart_cover (k '' S) x
  obtain ⟨t, ht, eq⟩ := b'.property
  let i : S := ⟨t, ht⟩
  have bi : b' = imageIndex k i := Subtype.ext eq.symm
  subst b'
  have h := congrArg (fun f => f.val.hom.base p) (chartTransport_map k S i)
  change p ∈ (affineBaseBlowupChart _ _).val.hom.base ⁻¹' Set.range _ ↔
    ((affineBaseBlowupChart _ _ ≫ affineBaseBlowupMapOfImage S k).val.hom.base p) ∈ Set.range _
  rw [h, chart_overlap_range]
  change p ∈ basicOpen _ ↔ (affineMap (chartTransport k S i)).val.hom.base p ∈
    (affineBaseBlowupChart S i).val.hom.base ⁻¹' Set.range (affineBaseBlowupChart S a).val.hom.base
  rw [chart_overlap_range]
  change _ ∉ p.asIdeal ↔ chartTransport k S i (blowupChartRatio S i a) ∉ p.asIdeal
  rw [chartTransport_ratio]

/-- The blowup of an extended generating family is a closed subscheme of
the base change of the original blowup, for an arbitrary map of affines. -/
theorem affineBaseBlowup_isClosedImmersion_baseChange (k : A →*₀ B) (S : Set A) :
    IsClosedImmersion (pullback.lift (affineBaseBlowupMap (k '' S))
      (affineBaseBlowupMapOfImage S k) (affineBaseBlowupMapOfImage_over S k).symm) := by
  let p := affineBaseBlowupMap S
  let p' := affineBaseBlowupMap (k '' S)
  let v := affineBaseBlowupMapOfImage S k
  let sq := IsPullback.of_hasPullback (affineMap k) p
  let l := pullback.lift p' v (affineBaseBlowupMapOfImage_over S k).symm
  have lf : l ≫ pullback.fst _ p = p' := pullback.lift_fst _ _ _
  have ls : l ≫ pullback.snd _ p = v := pullback.lift_snd _ _ _
  apply IsClosedImmersion.of_targetOpenCover (f := l)
  intro z
  obtain ⟨a, x, hx⟩ := affineBaseBlowupChart_cover S ((pullback.snd (affineMap k) p).val.hom.base z)
  let i := affineBaseBlowupChart S a
  let i' := affineBaseBlowupChart (k '' S) (imageIndex k a)
  let f := affineMap (pointedPushoutInl k (coeff S a))
  let g := affineMap (pointedPushoutInr k (coeff S a))
  let q := chartQuotient k S a
  have hfg : f ≫ affineMap k = (g ≫ i) ≫ p := by
    rw [Category.assoc, affineBaseBlowupChart_over]
    exact (affine_pushout_isPullback k (coeff S a)).w
  let m := sq.lift f (g ≫ i) hfg
  have mf : m ≫ pullback.fst _ p = f := sq.lift_fst _ _ _
  have ms : m ≫ pullback.snd _ p = g ≫ i := sq.lift_snd _ _ _
  have big : IsPullback (m ≫ pullback.fst _ p) g (affineMap k) (i ≫ p) := by
    rw [mf, affineBaseBlowupChart_over]
    exact affine_pushout_isPullback k (coeff S a)
  have middle := big.of_right ms sq
  obtain ⟨hm, rm⟩ := openPullback_properties middle
  have cc : i' ≫ l = affineMap q ≫ m := sq.hom_ext (by
    rw [Category.assoc, lf, Category.assoc, mf, affineBaseBlowupChart_over,
      ← chart_affineMap_comp, chartQuotient_coeff]) (by
    rw [Category.assoc, ls, Category.assoc, ms, ← Category.assoc, ← chart_affineMap_comp]
    exact chartTransport_map k S a)
  have rr : Set.range i'.val.hom.base = l.val.hom.base ⁻¹' Set.range m.val.hom.base := by
    rw [rm]
    change Set.range i'.val.hom.base = (l ≫ pullback.snd _ p).val.hom.base ⁻¹' _
    rw [ls]
    exact chartTransport_range k S a
  exact ⟨_, _, m, i', affineMap q, hm, rm.symm ▸ ⟨x, hx⟩, isPullback_of_open_range cc rr,
    affineMap_isClosedImmersion q (exists_surjective_blowupChart_baseChange k S a).choose_spec.1⟩

end NagataVerification.PointedMonoidScheme
