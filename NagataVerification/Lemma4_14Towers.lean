import NagataVerification.Lemma4_14
import NagataVerification.Lemma4_14Invertibility
import NagataVerification.Construction2_30Gluing
import NagataVerification.Definition2_27Geometry
import NagataVerification.ProperGraph

set_option linter.style.header false

/-! # Common schematic images of finite blowup towers

A schematically dense open determines the same closed refinement of the
relative product in either order. Its maps to the two factors are themselves
finite towers of blowups preserving the open.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
variable {X Y Z U T : PointedMonoidScheme.{u}}

/-- If the common open is schematically dominant in the blowup of the extended
ideal, that blowup realizes its schematic image in the relative product. -/
private theorem closed_blowup_comparison_of_dense
    {I : IdealSheaf Z}
    (D : AffineBlowupCover I) (g : Y ⟶ Z) (E : AffineBlowupCover (I.extend g))
    (v : E.blowup ⟶ D.blowup) (hv : E.blowupMap ≫ g = v ≫ D.blowupMap)
    (j : U ⟶ E.blowup) (dense : InjectiveOnSections j)
    (unit : Set.range (j ≫ E.blowupMap ≫ g).val.hom.base ⊆ I.unitLocus)
    (qc : IsQuasiCompact (j ≫ pullback.lift E.blowupMap v hv)) :
    IsClosedImmersion (pullback.lift E.blowupMap v hv) := by
  let k := pullback.lift E.blowupMap v hv
  let x := pullback.fst g D.blowupMap
  let y := pullback.snd g D.blowupMap
  obtain ⟨C, u, c, im, dom⟩ := exists_schematicImage (j ≫ k) qc
  have over : (c ≫ x) ≫ g = (c ≫ y) ≫ D.blowupMap := by
    simp only [x, y, Category.assoc, pullback.condition]
  have unit' : Set.range (u ≫ c ≫ y).val.hom.base ⊆ (I.extend D.blowupMap).unitLocus := by
    rintro _ ⟨z, rfl⟩
    apply IdealSheaf.mem_unitLocus_extend
    apply unit
    refine ⟨z, ?_⟩
    have w : (u ≫ c ≫ y) ≫ D.blowupMap = j ≫ E.blowupMap ≫ g := by
      rw [← Category.assoc u, im.fac]
      simp only [k, y, Category.assoc, pullback.lift_snd_assoc, hv]
    exact (congrArg (fun r : U ⟶ Z => r.val.hom.base z) w).symm
  have ci : (I.extend ((c ≫ x) ≫ g)).IsInvertible := by
    rw [over, IdealSheaf.extend_comp]
    exact D.blowup_invertible.extend_of_dense_unitLocus (c ≫ y) u dom unit'
  obtain ⟨t, tx, _⟩ := E.blowup_terminal C (c ≫ x)
    ((IdealSheaf.extend_comp I (c ≫ x) g) ▸ ci)
  have ty : t ≫ v = c ≫ y := by
    apply (D.blowup_terminal C ((c ≫ x) ≫ g) ci).unique
    · rw [Category.assoc, ← hv, ← Category.assoc, tx]
    · exact over.symm
  have tk : t ≫ k = c := by
    apply pullback.hom_ext
    · simpa only [k, x, Category.assoc, pullback.lift_fst] using tx
    · simpa only [k, y, Category.assoc, pullback.lift_snd] using ty
  obtain ⟨a, ac, _⟩ := dense.factor_closed k c im.closed u im.fac
  have at' : a ≫ t = 𝟙 _ := by
    apply (E.blowup_terminal _ _ E.blowup_invertible).unique
    · rw [Category.assoc, tx, ← Category.assoc, ac]
      exact pullback.lift_fst _ _ _
    · exact Category.id_comp _
  have : Mono c := im.closed.mono
  have ta : t ≫ a = 𝟙 _ := (cancel_mono c).mp (by rw [Category.assoc, ac, tk, Category.id_comp])
  have : IsIso a := ⟨⟨t, at', ta⟩⟩
  change IsClosedImmersion k
  rw [← ac]
  exact (isClosedImmersion_of_isIso a).comp im.closed

/-- The strict transform under one blowup is the blowup of the extended ideal.
The pullback over the common open and its schematic density are included. -/
theorem schematicImage_blowup_of_extended_ideal
    {I : IdealSheaf Z}
    (D : AffineBlowupCover I) (g : Y ⟶ Z) (E : AffineBlowupCover (I.extend g))
    (fin : ∀ i, (E.generators i).Finite) (o : U ⟶ Y) [SheafedSpace.IsOpenImmersion o.val]
    (dense : InjectiveOnSections o) (qc : IsQuasiCompact o)
    (unit : Set.range (o ≫ g).val.hom.base ⊆ I.unitLocus) :
    ∃ (v : E.blowup ⟶ D.blowup) (hv : E.blowupMap ≫ g = v ≫ D.blowupMap)
      (j : U ⟶ E.blowup),
      IsPullback j (𝟙 _) E.blowupMap o ∧ IsSchematicallyDense j ∧
      IsSchematicImage (j ≫ pullback.lift E.blowupMap v hv) j
        (pullback.lift E.blowupMap v hv) := by
  have hu : Set.range o.val.hom.base ⊆ (I.extend g).unitLocus := by
    rintro _ ⟨z, rfl⟩
    exact IdealSheaf.mem_unitLocus_extend I g _ (unit ⟨z, rfl⟩)
  obtain ⟨j, sq⟩ := E.isPullback_of_invertible o
    ((I.extend g).isInvertible_extend_of_range_unitLocus o hu)
  have hj := injectiveOnSections_blowup E o j sq dense
  have jo : j ≫ E.blowupMap = o := by simpa only [Category.id_comp] using sq.w
  obtain ⟨v, hv, _⟩ := D.blowup_terminal _ (E.blowupMap ≫ g)
    ((I.extend_comp E.blowupMap g).symm ▸ E.blowup_invertible)
  let k := pullback.lift E.blowupMap v hv.symm
  have hk := (E.isProper fin).of_comp_separated k (pullback.fst _ _)
    (D.hasClosedDiagonal.isSeparated.baseChange (IsPullback.of_hasPullback g D.blowupMap).flip)
    (pullback.lift_fst _ _ _)
  have hqc : IsQuasiCompact (j ≫ k) := (qc.baseChange sq.flip).comp hk.2.1.2
  have hunit : Set.range (j ≫ E.blowupMap ≫ g).val.hom.base ⊆ I.unitLocus := by
    rwa [← Category.assoc, jo]
  have closed := closed_blowup_comparison_of_dense D g E v hv.symm j hj hunit hqc
  exact ⟨v, hv.symm, j, sq, ⟨(openPullback_properties sq).1, hj⟩, hj.isSchematicImage k closed⟩

/-- Change the right factor of a relative product. A closed comparison over
the preceding closed subscheme gives a closed comparison over the new product. -/
private theorem change_right_of_closed {A B N H : PointedMonoidScheme.{u}}
    {q : X ⟶ Y} {p : A ⟶ Y} (t : B ⟶ A) (i : N ⟶ pullback q p)
    (hi : IsClosedImmersion i) (m : H ⟶ N) (v : H ⟶ B)
    (comm : m ≫ i ≫ pullback.snd q p = v ≫ t)
    (h : IsClosedImmersion (pullback.lift m v comm)) :
    ∃ k : H ⟶ pullback q (t ≫ p), IsClosedImmersion k ∧
      k ≫ pullback.fst _ _ = m ≫ i ≫ pullback.fst _ _ ∧ k ≫ pullback.snd _ _ = v := by
  let b := pullback.snd q p
  let e := pullbackRightPullbackFstIso b t i
  let e' := pullbackLeftPullbackSndIso q p t
  let s := pullback.snd i (pullback.fst b t)
  have hs : IsClosedImmersion s := hi.baseChange (IsPullback.of_hasPullback _ _)
  refine ⟨pullback.lift m v comm ≫ e.inv ≫ s ≫ e'.hom,
    h.comp ((isClosedImmersion_of_isIso e.inv).comp (hs.comp (isClosedImmersion_of_isIso e'.hom))),
    ?_, ?_⟩ <;> simp [e, e', s, b]

/-- Pull a finite tower back in the sense of strict transforms. The new
tower is a closed subscheme of the fiber product and has the same dense open. -/
theorem IsModificationPreserving.exists_closed_transform
    {W : Opens Y.toSheafedSpace} {p : Z ⟶ Y} (hp : IsModificationPreserving W p)
    (q : X ⟶ Y) (o : U ⟶ X) [ho : SheafedSpace.IsOpenImmersion o.val]
    (dense : InjectiveOnSections o) (qc : IsQuasiCompact o)
    (sub : Set.range (o ≫ q).val.hom.base ⊆ W) :
    ∃ (H : PointedMonoidScheme.{u}) (k : H ⟶ pullback q p) (j : U ⟶ H),
      IsClosedImmersion k ∧
      IsModificationPreserving ((Opens.map q.val.hom.base).obj W) (k ≫ pullback.fst _ _) ∧
      IsPullback j (𝟙 _) (k ≫ pullback.fst _ _) o ∧ IsSchematicallyDense j := by
  induction hp with
  | id =>
    let sq := IsPullback.id_horiz q
    refine ⟨X, sq.isoPullback.hom, o, isClosedImmersion_of_isIso _, ?_, ?_, ⟨ho, dense⟩⟩
    · rw [sq.isoPullback_hom_fst]
      exact .id
    · rw [sq.isoPullback_hom_fst]
      exact IsPullback.id_vert o
  | @iso Z T p prev e ih =>
    obtain ⟨N, i, j, hi, ha, sj, dj⟩ := ih
    let b := i ≫ pullback.snd q p
    have sq : IsPullback (𝟙 N) (b ≫ e.inv) b e.hom :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have closed : IsClosedImmersion (pullback.lift (𝟙 N) (b ≫ e.inv) sq.w) := by
      have eq : pullback.lift (𝟙 N) (b ≫ e.inv) sq.w = sq.isoPullback.hom := by
        apply pullback.hom_ext <;> simp
      rw [eq]
      exact isClosedImmersion_of_isIso _
    obtain ⟨k, hk, ka, _⟩ := change_right_of_closed e.hom i hi (𝟙 N) (b ≫ e.inv) sq.w closed
    rw [Category.id_comp] at ka
    exact ⟨N, k, j, hk, ka ▸ ha, ka ▸ sj, dj⟩
  | @blowup Z p prev I D fin unit ih =>
    obtain ⟨N, i, j, hi, ha, sj, dj⟩ := ih
    let a := i ≫ pullback.fst q p
    let b := i ≫ pullback.snd q p
    have ab : a ≫ q = b ≫ p := by simp only [a, b, Category.assoc, pullback.condition]
    have center : I.HasFiniteAffinePresentations := by
      intro z
      obtain ⟨d, hit⟩ := D.covers z
      exact ⟨_, D.incl d, D.generators d, D.isOpen d, hit, fin d, D.presents d⟩
    obtain ⟨E, fin', _, _⟩ :=
      exists_blowup_of_finite_affine_presentations (I.extend b) (center.extend b)
    have ja : j ≫ a = o := by simpa only [Category.id_comp] using sj.w
    have open_j : SheafedSpace.IsOpenImmersion j.val := dj.1
    have unit' : Set.range (j ≫ b).val.hom.base ⊆ I.unitLocus := by
      rintro _ ⟨z, rfl⟩
      apply unit
      have eq : (j ≫ b) ≫ p = o ≫ q := by rw [Category.assoc, ← ab, ← Category.assoc, ja]
      change ((j ≫ b) ≫ p).val.hom.base z ∈ W
      rw [eq]
      exact sub ⟨z, rfl⟩
    obtain ⟨v, hv, l, sl, dl, img⟩ :=
      schematicImage_blowup_of_extended_ideal D b E fin' j dj.2 (qc.baseChange sj.flip) unit'
    obtain ⟨k, hk, ka, _⟩ := change_right_of_closed D.blowupMap i hi E.blowupMap v hv img.closed
    have hu : (Opens.map a.val.hom.base).obj ((Opens.map q.val.hom.base).obj W) ≤
        (I.extend b).unitLocus := by
      intro n hn
      apply IdealSheaf.mem_unitLocus_extend
      apply unit
      change (b ≫ p).val.hom.base n ∈ W
      rwa [← ab]
    have tower := ha.blowup E fin' hu
    have above := sl.paste_vert sj
    rw [Category.id_comp] at above
    exact ⟨_, k, l, hk, ka ▸ tower, ka ▸ above, dl⟩

/-- Every strict-transform representative inherits the modification over the
source once the original open is schematically dense there. -/
theorem IsStrictTransform.isModificationPreserving {W : Opens Y.toSheafedSpace}
    {p : Z ⟶ Y} (hp : IsModificationPreserving W p) {g : X ⟶ Y}
    {a : U ⟶ Y} {j : U ⟶ T} {i : T ⟶ pullback g p}
    (h : IsStrictTransform (IsPullback.of_hasPullback g p) a j i)
    (u : U ⟶ X) (sq : IsPullback u (𝟙 _) g a)
    (dense : InjectiveOnSections u) (qc : IsQuasiCompact u)
    (sub : Set.range a.val.hom.base ⊆ W) :
    IsModificationPreserving ((Opens.map g.val.hom.base).obj W) (i ≫ pullback.fst _ _) := by
  have oa : SheafedSpace.IsOpenImmersion a.val := h.open_base
  have ou : SheafedSpace.IsOpenImmersion u.val := (openPullback_properties sq).1
  have ua : u ≫ g = a := by simpa only [Category.id_comp] using sq.w
  obtain ⟨K, c, l, hc, tower, sl, dl⟩ := hp.exists_closed_transform g u dense qc (ua ▸ sub)
  have lo : (l ≫ c) ≫ pullback.fst _ _ = u := by
    simpa only [Category.assoc, Category.id_comp] using sl.w
  have over : ((l ≫ c) ≫ pullback.snd g p) ≫ p = (𝟙 _) ≫ a := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, lo]
    exact sq.w
  obtain ⟨v, hv, vi⟩ := h.sourceOver.exists_lift u (𝟙 U) sq.w
  rw [Category.comp_id] at vi
  obtain ⟨w, hw, wi⟩ := h.baseOver.exists_lift ((l ≫ c) ≫ pullback.snd _ _) (𝟙 U) over
  rw [Category.comp_id] at wi
  have eq : j ≫ i = l ≫ c := by
    apply pullback.hom_ext
    · simpa only [vi, Category.id_comp, lo] using hv
    · simpa only [wi, Category.id_comp] using hw
  have im : IsSchematicImage (j ≫ i) l c := eq ▸ dl.2.isSchematicImage c hc
  obtain ⟨e, ⟨ec, _⟩, _⟩ := h.image.existsUnique_iso im
  rw [← ec, Category.assoc]
  exact tower.iso e

/-- A lift of the designated open through a map that is an isomorphism over
it is uniquely determined over the base. -/
private theorem eq_lift_of_isoOver {W : Opens Y.toSheafedSpace} {p : Z ⟶ Y}
    (hp : IsIsoOver p W) {f g : Y.restrict W ⟶ Z}
    (hf : f ≫ p = Y.ofRestrict W) (hg : g ≫ p = Y.ofRestrict W) : f = g := by
  obtain ⟨j, sq⟩ := hp
  have uniq (r : Y.restrict W ⟶ Z) (w : r ≫ p = Y.ofRestrict W) : r = j := by
    obtain ⟨k, kj, ki⟩ := sq.exists_lift r (𝟙 _) (w.trans (Category.id_comp _).symm)
    rw [Category.comp_id] at ki
    simpa only [ki, Category.id_comp] using kj.symm
  exact (uniq f hf).trans (uniq g hg).symm

/-- The common open has a unique diagonal lift to the relative product of two
towers preserving it. -/
private theorem product_lift_unique {W : Opens Y.toSheafedSpace} {p : Z ⟶ Y} {q : X ⟶ Y}
    (hp : IsIsoOver p W) (hq : IsIsoOver q W) (f g : Y.restrict W ⟶ pullback p q)
    (hf : (f ≫ pullback.fst _ _) ≫ p = Y.ofRestrict W)
    (hg : (g ≫ pullback.fst _ _) ≫ p = Y.ofRestrict W) : f = g := by
  apply pullback.hom_ext
  · exact eq_lift_of_isoOver hp hf hg
  · apply eq_lift_of_isoOver hq
    · simpa only [Category.assoc, pullback.condition] using hf
    · simpa only [Category.assoc, pullback.condition] using hg

/-- The schematic image of the diagonal lift of a quasi-compact schematically
dense open in the product of two modifications is simultaneously a finite tower
of blowups over both of them. Both projections preserve the designated open. -/
theorem exists_common_schematicImage_modification {W : Opens Y.toSheafedSpace}
    (dense : InjectiveOnSections (Y.ofRestrict W)) (qc : IsQuasiCompact (Y.ofRestrict W))
    {p : Z ⟶ Y} {q : X ⟶ Y} (hp : IsModificationPreserving W p)
    (hq : IsModificationPreserving W q) :
    ∃ (H : PointedMonoidScheme.{u}) (j : Y.restrict W ⟶ H) (i : H ⟶ pullback p q),
      IsSchematicImage (j ≫ i) j i ∧ IsSchematicallyDense j ∧
      IsPullback j (𝟙 _) ((i ≫ pullback.fst _ _) ≫ p) (Y.ofRestrict W) ∧
      IsModificationPreserving ((Opens.map p.val.hom.base).obj W) (i ≫ pullback.fst _ _) ∧
      IsModificationPreserving ((Opens.map q.val.hom.base).obj W) (i ≫ pullback.snd _ _) := by
  obtain ⟨a, sa, da⟩ := hp.exists_schematicallyDense_lift dense
  obtain ⟨b, sb, db⟩ := hq.exists_schematicallyDense_lift dense
  have oa : SheafedSpace.IsOpenImmersion a.val := da.1
  have ob : SheafedSpace.IsOpenImmersion b.val := db.1
  have ap : a ≫ p = Y.ofRestrict W := by simpa only [Category.id_comp] using sa.w
  have bq : b ≫ q = Y.ofRestrict W := by simpa only [Category.id_comp] using sb.w
  have sub : Set.range (Y.ofRestrict W).val.hom.base ⊆ W := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  obtain ⟨H, i, j, hi, left, sj, dj⟩ :=
    hq.exists_closed_transform p a da.2 (qc.baseChange sa.flip) (ap ▸ sub)
  obtain ⟨K, k, l, hk, right, sl, dl⟩ :=
    hp.exists_closed_transform q b db.2 (qc.baseChange sb.flip) (bq ▸ sub)
  let e := pullbackSymmetry q p
  have sj' : IsPullback j (𝟙 _) ((i ≫ pullback.fst p q) ≫ p) (Y.ofRestrict W) := by
    simpa only [Category.id_comp] using sj.paste_vert sa
  have lq : l ≫ k ≫ pullback.fst q p = b := by
    simpa only [Category.id_comp] using sl.w
  have eql : l ≫ k ≫ e.hom = j ≫ i := by
    apply product_lift_unique hp.proper_and_isoOver.2 hq.proper_and_isoOver.2
    · have w : ((l ≫ k) ≫ pullback.snd q p) ≫ p = Y.ofRestrict W := by
        rw [Category.assoc, ← pullback.condition]
        simpa only [Category.assoc] using (congrArg (· ≫ q) lq).trans bq
      simpa only [e, Category.assoc, pullbackSymmetry_hom_comp_fst_assoc] using w
    · simpa only [Category.assoc, Category.id_comp] using sj'.w
  have im := dj.2.isSchematicImage i hi
  have kr : IsClosedImmersion (k ≫ e.hom) := hk.comp (isClosedImmersion_of_isIso _)
  have im' : IsSchematicImage (j ≫ i) l (k ≫ e.hom) := eql ▸ dl.2.isSchematicImage _ kr
  obtain ⟨r, ⟨ri, _⟩, _⟩ := im.existsUnique_iso im'
  have sx : i ≫ pullback.snd p q = r.hom ≫ k ≫ pullback.fst q p := by
    rw [← ri]
    simp only [e, Category.assoc, pullbackSymmetry_hom_comp_snd]
  exact ⟨H, j, i, im, dj, sj', left, sx ▸ right.iso r⟩

end NagataVerification.PointedMonoidScheme
