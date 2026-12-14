import NagataVerification.Definition4_2
import NagataVerification.Remark2_32
import NagataVerification.Proposition4_9Chart
import NagataVerification.Proposition4_9Gluing
import NagataVerification.Proposition4_9Iteration
import NagataVerification.Lemma4_7Boundary

set_option linter.style.header false

/-!
# Proposition 4.9 — modifications and the strict transform

STATUS: verified. The preliminary blowup gives cancellable boundary. The
affine chart modifications admit a common refinement preserving the open,
and the open local strict transforms glue to an open immersion. The
result is stated both for an open restriction and for a chosen immersion.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- On a Rees chart, cancellation of a coefficient survives inside the
localization and the distinguished open pulls back to that coefficient's open. -/
theorem HasCancellableBoundary.blowup {I : IdealSheaf Y} {W : Opens Y.toSheafedSpace}
    (h : HasCancellableBoundary Y W) (D : AffineBlowupCover I) :
    HasCancellableBoundary D.blowup ((Opens.map D.blowupMap.val.hom.base).obj W) := by
  intro x
  obtain ⟨i,y,hy⟩ := D.inclusion_covers x
  let S := D.generators i
  obtain ⟨u,z,hz⟩ := affineBaseBlowupChart_cover S y
  let c := affineBaseBlowupChart S u
  let j := c ≫ D.inclusion i
  let k := blowupChartCoefficientMap (Localization.Away.monoidOf u.val)
    ⟨u.val,Submonoid.mem_powers u.val⟩ S
  have hi := D.isOpen i
  obtain ⟨t,ht,eq⟩ := h.on_affine_open (D.incl i)
  have fac : j ≫ D.blowupMap = affineMap k ≫ D.incl i := by
    change (c ≫ D.inclusion i) ≫ D.blowupMap = _
    rw [Category.assoc,D.inclusion_over]
    change c ≫ affineBaseBlowupMap S ≫ D.incl i = _
    rw [← Category.assoc,affineBaseBlowupChart_over]
  refine ⟨.of _,j,k t,inferInstanceAs (SheafedSpace.IsOpenImmersion (c.val ≫ (D.inclusion i).val)),
    ⟨z,(congrArg (D.inclusion i).val.hom.base hz).trans hy⟩,?_,?_⟩
  · exact blowupChart_preserves_cancellation _ _ S t (fun _ _ H => ht H)
  · change (j ≫ D.blowupMap).val.hom.base ⁻¹' (W : Set _) = _
    rw [fac]
    change comap k ⁻¹' ((D.incl i).val.hom.base ⁻¹' (W : Set _)) = _
    exact (congrArg (Set.preimage (comap k)) eq).trans (comap_preimage_basicOpen k t)

theorem IsModificationPreserving.hasCancellableBoundary {W : Opens Y.toSheafedSpace}
    {p : X ⟶ Y} (hp : IsModificationPreserving W p) (hw : HasCancellableBoundary Y W) :
    HasCancellableBoundary X ((Opens.map p.val.hom.base).obj W) := by
  induction hp with
  | id => exact hw
  | blowup prev D fin unit ih => exact ih.blowup D
  | iso prev e ih =>
    have : IsIso e.hom.val := (forgetToSheafedSpace.mapIso e).isIso_hom
    exact ih.extend_open e.hom

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y U V B P : PointedMonoidScheme.{u}}

/-- Replacing the common open by an isomorphic scheme gives the same strict
transform, with the source map precomposed by that isomorphism. -/
theorem IsStrictTransform.precomp_iso {g : X ⟶ Y} {p : B ⟶ Y}
    {x : P ⟶ X} {b : P ⟶ B} {prod : IsPullback x b g p}
    {T : PointedMonoidScheme.{u}} {o : U ⟶ Y} {j : U ⟶ T} {k : T ⟶ P}
    (h : IsStrictTransform prod o j k) (e : V ≅ U) :
    IsStrictTransform prod (e.hom ≫ o) (e.hom ≫ j) k := by
  have : IsIso e.hom.val := (forgetToSheafedSpace.mapIso e).isIso_hom
  have ho : SheafedSpace.IsOpenImmersion o.val := h.open_base
  refine ⟨inferInstanceAs (SheafedSpace.IsOpenImmersion (e.hom.val ≫ o.val)), ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using (IsPullback.id_vert e.hom).paste_horiz h.sourceOver
  · simpa only [Category.assoc] using (IsPullback.id_vert e.hom).paste_horiz h.baseOver
  · simpa only [Category.assoc] using h.image.precomp_dense (injectiveOnSections_of_isIso e.hom)

/-- The model with cancellable boundary and a schematically dense common open
can be modified into an open strict transform. -/
theorem exists_open_strictTransform_of_cancellable_boundary (g : X ⟶ Y) (sep : IsSeparated g)
    (ft : OfFiniteType g) (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (W : Opens Y.toSheafedSpace) (cw : IsCompact W.carrier) (bound : HasCancellableBoundary Y W)
    (s : Y.restrict W ⟶ X) (src : IsPullback s (𝟙 _) g (Y.ofRestrict W))
    (dense : InjectiveOnSections s) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (T : PointedMonoidScheme.{u})
      (j : Y.restrict W ⟶ T) (k : T ⟶ pullback g p),
      IsModificationPreserving W p ∧ HasCancellableBoundary Z ((Opens.map p.val.hom.base).obj W) ∧
      IsStrictTransform (IsPullback.of_hasPullback g p) (Y.ofRestrict W) j k ∧
      SheafedSpace.IsOpenImmersion (k ≫ pullback.snd g p).val := by
  classical
  obtain ⟨ι, fi, A, i, M, q, v, hi, cover, mods, hv, vfac⟩ :=
    exists_finite_open_chart_modifications qc qs W cw bound g ft s src dense
  obtain ⟨Z, p, modification, lifts⟩ := exists_common_modification W M q Finset.univ
    (fun a _ => mods a)
  obtain ⟨_, u, base⟩ := modification.proper_and_isoOver
  have bound' := modification.hasCancellableBoundary bound
  have hu := (openPullback_properties base).1
  have urange : Set.range u.val.hom.base = p.val.hom.base ⁻¹' (W : Set _) := by
    rw [(openPullback_properties base).2]
    change _ ⁻¹' Set.range (Subtype.val : W → Y.toSheafedSpace) = _
    rw [Subtype.range_coe]
  have du : InjectiveOnSections u := by
    apply (HasCancellableBoundary.isSchematicallyDense u _).2
    exact (show (⟨Set.range u.val.hom.base,hu.base_open.isOpen_range⟩ : Opens Z.toSheafedSpace)
      = (Opens.map p.val.hom.base).obj W from SetLike.ext' urange) ▸ bound'
  have cq : IsQuasiCompact (Y.ofRestrict W) := qs.isQuasiCompact_open _ (by
    change IsCompact (Set.range (Subtype.val : W → Y.toSheafedSpace))
    rwa [Subtype.range_coe])
  let prod := IsPullback.of_hasPullback g p
  obtain ⟨T, j, k, image, dj, sx, sz, above⟩ := exists_strictTransform_with_dense_open cq src base prod
  have sepf : IsSeparated (k ≫ pullback.snd g p) := image.image.closed.isProper.1.comp (sep.baseChange prod)
  let a := fun n => openBaseChangeFst (k ≫ pullback.fst g p) (i n)
  let b := fun n => openBaseChangeSnd (k ≫ pullback.fst g p) (i n)
  have pull n : IsPullback (a n) (b n) (k ≫ pullback.fst g p) (i n) := openBaseChange_isPullback _ _
  have cov (x : T.toSheafedSpace) : ∃ n, x ∈ Set.range (a n).val.hom.base := by
    obtain ⟨n, hn⟩ := cover ((k ≫ pullback.fst g p).val.hom.base x)
    exact ⟨n,(openPullback_properties (pull n)).2 ▸ hn⟩
  refine ⟨Z,p,T,j,k,modification,bound',image,
    isOpenImmersion_of_dense_iso_and_open_charts sepf above du a cov ?_⟩
  intro n
  obtain ⟨r, hr⟩ := lifts n (Finset.mem_univ n)
  obtain ⟨proper, sm, mid⟩ := (mods n).proper_and_isoOver
  exact isOpenImmersion_transform_chart_of_open_model src base du prod image.image.closed dj.2
    sx sz proper.1 mid hr (vfac n) (pull n)

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y U Z : PointedMonoidScheme.{u}}

/-- The identification with a specified open restriction, retaining the
chosen open and its structural map. -/
theorem exists_open_iso_of_range (j : U ⟶ Y) [hj : SheafedSpace.IsOpenImmersion j.val]
    (W : Opens Y.toSheafedSpace) (hr : Set.range j.val.hom.base = (W : Set _)) :
    ∃ e : U ≅ Y.restrict W, e.hom ≫ Y.ofRestrict W = j := by
  let i := Y.ofRestrict W
  have eq : Set.range j.val.hom.base = Set.range i.val.hom.base :=
    hr.trans (show Set.range i.val.hom.base = (W : Set _) from Subtype.range_coe).symm
  let e := PresheafedSpace.IsOpenImmersion.isoOfRangeEq j.val.hom i.val.hom eq
  refine ⟨isoOfSheafedSpaceIso (SheafedSpace.isoMk e), ?_⟩
  apply Subtype.ext
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_fac i.val.hom j.val.hom (le_of_eq eq)

/-- The first boundary blowup realizes the reduction to a scheme with
cancellable boundary and a strict transform with schematically dense common
open. All relevant morphisms remain separated and of finite type. -/
theorem exists_preliminary_open_modification (g : X ⟶ Y) (sep : IsSeparated g)
    (ft : OfFiniteType g) (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (W : Opens Y.toSheafedSpace) (cw : IsCompact W.carrier) (over : IsIsoOver g W) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (T : PointedMonoidScheme.{u})
      (j : Y.restrict W ⟶ T) (k : T ⟶ pullback g p)
      (e : Y.restrict W ≅ Z.restrict ((Opens.map p.val.hom.base).obj W)),
      IsModificationPreserving W p ∧ HasCancellableBoundary Z ((Opens.map p.val.hom.base).obj W) ∧
      IsStrictTransform (IsPullback.of_hasPullback g p) (Y.ofRestrict W) j k ∧
      IsSchematicallyDense j ∧ IsSeparated (k ≫ pullback.snd g p) ∧ OfFiniteType (k ≫ pullback.snd g p) ∧
      IsPullback (e.inv ≫ j) (𝟙 _) (k ≫ pullback.snd g p)
        (Z.ofRestrict ((Opens.map p.val.hom.base).obj W)) ∧
      e.hom ≫ Z.ofRestrict ((Opens.map p.val.hom.base).obj W) = (j ≫ k) ≫ pullback.snd g p := by
  obtain ⟨s, src⟩ := over
  obtain ⟨Z, p, u, modif, hp, base, hu, _, bound⟩ := exists_modification_with_cancellable_boundary qc qs W cw
  have qo : IsQuasiCompact (Y.ofRestrict W) := qs.isQuasiCompact_open _ (by
    change IsCompact (Set.range (Subtype.val : W → Y.toSheafedSpace))
    rwa [Subtype.range_coe])
  let prod := IsPullback.of_hasPullback g p
  obtain ⟨T,j,k,image,dense,sx,sz,over'⟩ := exists_strictTransform_with_dense_open qo src base prod
  let W' := (Opens.map p.val.hom.base).obj W
  obtain ⟨e, he⟩ := exists_open_iso_of_range u W' (by
    rw [(openPullback_properties base).2]
    change _ ⁻¹' Set.range (Subtype.val : W → Y.toSheafedSpace) = _
    rw [Subtype.range_coe]; rfl)
  have hei : e.inv ≫ u = Z.ofRestrict W' := by rw [← he]; simp
  have op := image.image.closed.isProper
  refine ⟨Z,p,T,j,k,e,modif,bound,image,dense,op.1.comp (sep.baseChange prod),
    op.2.1.comp (ft.baseChange prod), ?_, ?_⟩
  · rw [← hei]
    exact (IsPullback.id_vert e.inv).paste_horiz over'
  · rw [Category.assoc, sz, he]

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Proposition 4.9. A separated finite-type map which is an isomorphism above
a quasi-compact open of a quasi-compact quasi-separated base has a finite
modification preserving this open in which its strict transform is open. The
boundary in the new base has cancellable local equations. -/
theorem exists_open_strictTransform_modification (g : X ⟶ Y) (sep : IsSeparated g)
    (ft : OfFiniteType g) (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (W : Opens Y.toSheafedSpace) (cw : IsCompact W.carrier) (over : IsIsoOver g W) :
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (T : PointedMonoidScheme.{u})
      (j : Y.restrict W ⟶ T) (k : T ⟶ pullback g p),
      IsModificationPreserving W p ∧ HasCancellableBoundary Z ((Opens.map p.val.hom.base).obj W) ∧
      IsStrictTransform (IsPullback.of_hasPullback g p) (Y.ofRestrict W) j k ∧
      SheafedSpace.IsOpenImmersion (k ≫ pullback.snd g p).val := by
  obtain ⟨B, p, A, j, k, e, modif, bound, strict, dense, sepA, ftA, sq, eq⟩ :=
    exists_preliminary_open_modification g sep ft qc qs W cw over
  let W' := (Opens.map p.val.hom.base).obj W
  have proper := modif.proper_and_isoOver.1
  have dense' := (injectiveOnSections_of_isIso e.inv).comp dense.2
  obtain ⟨Z, q, T, l, i, refines, bound', strict', isopen⟩ :=
    exists_open_strictTransform_of_cancellable_boundary (k ≫ pullback.snd g p) sepA ftA
      (proper.2.1.2.source qc) (proper.1.isQuasiSeparated.source qs) W'
      (proper.2.1.2 W W.isOpen cw) bound (e.inv ≫ j) sq dense'
  obtain ⟨i', total, projection⟩ := strict.compose_canonical eq.symm (strict'.precomp_iso e)
  exact ⟨Z, q ≫ p, T, e.hom ≫ l, i', modif.comp refines, bound', total, projection ▸ isopen⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y U : PointedMonoidScheme.{u}}

/-- Proposition 4.9 with the given open represented by a morphism. The
strict-transform factorization retains the chosen domain of that immersion. -/
theorem exists_open_strictTransform_modification_of_open (g : X ⟶ Y) (sep : IsSeparated g)
    (ft : OfFiniteType g) (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (a : U ⟶ Y) [ha : SheafedSpace.IsOpenImmersion a.val] (cU : IsQuasiCompactScheme U)
    (j : U ⟶ X) (src : IsPullback j (𝟙 _) g a) :
    let W : Opens Y.toSheafedSpace := ⟨Set.range a.val.hom.base,ha.base_open.isOpen_range⟩
    ∃ (Z : PointedMonoidScheme.{u}) (p : Z ⟶ Y) (T : PointedMonoidScheme.{u})
      (l : U ⟶ T) (k : T ⟶ pullback g p),
      IsModificationPreserving W p ∧ HasCancellableBoundary Z ((Opens.map p.val.hom.base).obj W) ∧
      IsStrictTransform (IsPullback.of_hasPullback g p) a l k ∧
      SheafedSpace.IsOpenImmersion (k ≫ pullback.snd g p).val := by
  let W : Opens Y.toSheafedSpace := ⟨Set.range a.val.hom.base,ha.base_open.isOpen_range⟩
  have cw : IsCompact W.carrier := by
    change IsCompact (Set.range a.val.hom.base)
    rw [← Set.image_univ]
    exact cU.image a.val.hom.base.hom.continuous
  obtain ⟨e, he⟩ := exists_open_iso_of_range a W rfl
  have inv : e.inv ≫ a = Y.ofRestrict W := by rw [← he]; simp
  have over : IsIsoOver g W := ⟨e.inv ≫ j,
    inv ▸ (IsPullback.id_vert e.inv).paste_horiz src⟩
  obtain ⟨Z,p,T,l,k,hp,hb,st,op⟩ := exists_open_strictTransform_modification g sep ft qc qs W cw over
  exact ⟨Z,p,T,e.hom ≫ l,k,hp,hb,he ▸ st.precomp_iso e,op⟩

end NagataVerification.PointedMonoidScheme
