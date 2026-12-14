import NagataVerification.Corollary4_10
import NagataVerification.Proposition4_9
import NagataVerification.Proposition4_16Models
import NagataVerification.Lemma4_6Geometry
import NagataVerification.Definition4_2
import NagataVerification.Lemma4_7
import NagataVerification.Lemma4_12
import NagataVerification.Definition2_33
import NagataVerification.Proposition3_10
import NagataVerification.Definition2_27Geometry

set_option linter.style.header false

/-! # Lemma 4.15 — isomorphism near the closure of a closed subset

Quasi-compact neighborhoods and finite-type ideal unit loci provide the
neighborhoods used in the modification. A proper open strict transform
with cancellable boundary is an isomorphism.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry PointedMonoidSpectrum

universe u
variable {X Y Z U T : PointedMonoidScheme.{u}}

/-- A compact subset of an open in a pointed monoid scheme has a
quasi-compact open neighborhood contained in that open. -/
theorem exists_quasiCompact_open_neighborhood (W : Opens X.toSheafedSpace)
    (T : Set X.toSheafedSpace) (cT : IsCompact T) (hT : T ⊆ W) :
    ∃ G : Opens X.toSheafedSpace, IsCompact G.carrier ∧ T ⊆ G ∧ G ≤ W := by
  classical
  choose A j hj hit sub using fun t : T => exists_affine_in_open X W.carrier W.isOpen t.val (hT t.property)
  let O (t : T) := Set.range (j t).val.hom.base
  obtain ⟨s, cov⟩ := cT.elim_finite_subcover O (fun i => (hj i).base_open.isOpen_range)
    (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hit _⟩)
  let G : Opens X.toSheafedSpace := ⟨⋃ i ∈ s, O i,
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (hj i).base_open.isOpen_range⟩
  refine ⟨G, s.isCompact_biUnion (fun i _ => isCompact_range_affine (j i)), cov, ?_⟩
  exact Set.iUnion_subset fun i => Set.iUnion_subset fun _ => sub i

private theorem unitLocus_affine_eq_union {A : Type u} [CommMonoidWithZero A] (S : Set A) :
    (IdealSheaf.affineGenerated S).unitLocus.carrier = ⋃ a ∈ S, basicOpen a := by
  classical
  ext x
  constructor
  · intro h
    by_contra! bad
    apply (show x ∈ (IdealSheaf.affineGenerated S).vanishingLocus from
      (IdealSheaf.mem_vanishingLocus_affineGenerated S x).mpr (by
        intro a ha
        by_contra hn
        exact bad (Set.mem_iUnion₂.mpr ⟨a,ha,hn⟩))) h
  · intro h
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp h
    by_contra hn
    exact hx ((IdealSheaf.mem_vanishingLocus_affineGenerated S x).mp hn ha)

/-- The unit locus of a locally finitely generated ideal of a quasi-compact
pointed monoid scheme is a quasi-compact open. -/
theorem IdealSheaf.HasFiniteAffinePresentations.isCompact_unitLocus {I : IdealSheaf X}
    (hi : I.HasFiniteAffinePresentations) (qc : IsQuasiCompactScheme X) :
    IsCompact I.unitLocus.carrier := by
  classical
  choose A j S hj hit finite present using hi
  let O (i : X.toSheafedSpace) := Set.range (j i).val.hom.base
  obtain ⟨s, cov⟩ := qc.elim_finite_subcover O (fun i => (hj i).base_open.isOpen_range)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, hit t⟩)
  let L (i : X.toSheafedSpace) := (j i).val.hom.base '' (IdealSheaf.affineGenerated (S i)).unitLocus.carrier
  have cs (i : X.toSheafedSpace) : IsCompact (L i) := by
    apply IsCompact.image _ (j i).val.hom.base.hom.continuous
    rw [unitLocus_affine_eq_union]
    apply (finite i).isCompact_biUnion
    intro a _
    rw [← principalLocalization_range a (Localization.Away.monoidOf a)]
    exact isCompact_range_affine (affineMap (MonoidWithZeroHom.ofClass (Localization.Away.monoidOf a)))
  have eq : I.unitLocus.carrier = ⋃ i ∈ s, L i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, is, y, hy⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
      have yy := IdealSheaf.mem_unitLocus_extend I (j i) y (hy.symm ▸ hx)
      exact Set.mem_iUnion₂.mpr ⟨i, is, y, (present i) ▸ yy, hy⟩
    · rintro hx
      obtain ⟨i, _, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
      exact (IdealSheaf.mem_unitLocus_extend_open_iff I (j i) y).mp ((present i).symm ▸ hy)
  exact eq.symm ▸ s.isCompact_biUnion (fun i _ => cs i)

/-- A proper morphism modified into an open strict transform over a
cancellable boundary becomes an isomorphism there. -/
theorem IsStrictTransform.isIso_of_open_proper {f : X ⟶ Y} {p : Z ⟶ Y}
    {i : U ⟶ Y} {j : U ⟶ T} {k : T ⟶ pullback f p}
    (im : IsStrictTransform (IsPullback.of_hasPullback f p) i j k)
    (proper : IsProper f) (openMap : SheafedSpace.IsOpenImmersion (k ≫ pullback.snd f p).val)
    (W : Opens Y.toSheafedSpace) (rangeI : Set.range i.val.hom.base = W.carrier)
    (boundary : HasCancellableBoundary Z ((Opens.map p.val.hom.base).obj W)) :
    IsIso (k ≫ pullback.snd f p) := by
  have hi : SheafedSpace.IsOpenImmersion i.val := im.open_base
  have h := openPullback_properties im.baseOver
  apply boundary.isIso_of_proper (k ≫ pullback.snd f p)
    (im.image.closed.isProper.comp (proper.baseChange (IsPullback.of_hasPullback _ _)))
  rw [rangeI] at h
  intro z hz
  obtain ⟨v, hv⟩ := h.2.ge hz
  exact ⟨j.val.hom.base v, hv⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- On one modification preserving V, the closure of its relative closed
subset has a quasi-compact open neighborhood whose intersection with V
lies in any chosen neighborhood of that subset. The closed set C is kept
explicit so that all subsequent inverse images of it still contain the closure. -/
theorem exists_separated_closure_neighborhood (qc : IsQuasiCompactScheme Y)
    (qs : IsQuasiSeparatedScheme Y) (V : Opens Y.toSheafedSpace) (cV : IsCompact V.carrier)
    (T : Set V) (closed : IsClosed T) (O : Opens Y.toSheafedSpace)
    (sub : (Subtype.val '' T : Set Y.toSheafedSpace) ⊆ O) :
    ∃ (B : PointedMonoidScheme.{u}) (p : B ⟶ Y) (v : Y.restrict V ⟶ B)
      (N : Opens B.toSheafedSpace) (C : Set B.toSheafedSpace),
      IsModificationPreserving V p ∧ IsPullback v (𝟙 _) p (Y.ofRestrict V) ∧
      IsCompact N.carrier ∧ IsClosed C ∧ v.val.hom.base '' T ⊆ C ∧ C ⊆ N ∧
      (∀ z ∈ N, p.val.hom.base z ∈ V → p.val.hom.base z ∈ O) := by
  classical
  let v₀ := Y.ofRestrict V
  have cs : CompactSpace V := isCompact_iff_compactSpace.mp cV
  have compactT := closed.isCompact.image (f := (Subtype.val : V → Y.toSheafedSpace)) continuous_subtype_val
  obtain ⟨G, cG, coverT, subO⟩ := exists_quasiCompact_open_neighborhood (V ⊓ O)
    (Subtype.val '' T) compactT (fun x hx => ⟨by obtain ⟨z, _, rfl⟩ := hx; exact z.property, sub hx⟩)
  let F : Opens V := ⟨Tᶜ, closed.isOpen_compl⟩
  let E := (Opens.isOpenEmbedding V).functor.obj F
  have noT : Disjoint (Subtype.val '' T : Set Y.toSheafedSpace) E.carrier := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    exact hy ((Subtype.ext eq : y = x).symm ▸ hx)
  have gap : V.carrier \ G.carrier ⊆ E.carrier := by
    rintro z ⟨hz, hn⟩
    exact ⟨⟨z,hz⟩, (fun h => hn (coverT ⟨⟨z,hz⟩, h, rfl⟩)), rfl⟩
  obtain ⟨H, cH, coverGap, subE⟩ := exists_quasiCompact_open_neighborhood E
    (V.carrier \ G.carrier) (cV.diff G.isOpen) gap
  obtain ⟨I, _, hI, iu⟩ := IdealSheaf.exists_finite_ideal_with_unitLocus qc qs G cG
  obtain ⟨J, _, hJ, ju⟩ := IdealSheaf.exists_finite_ideal_with_unitLocus qc qs H cH
  have unionV (y : Y.toSheafedSpace) (hy : y ∈ V) : y ∈ I.unitLocus ∨ y ∈ J.unitLocus := by
    rw [iu,ju]
    by_cases hg : y ∈ G
    · exact Or.inl hg
    · exact Or.inr (coverGap ⟨hy,hg⟩)
  obtain ⟨D⟩ := IdealSheaf.exists_boundarySeparation I J hI hJ V unionV
  have unit : V ≤ (I.join J).unitLocus := by
    intro y hy
    rcases unionV y hy with ⟨W, hw, one⟩ | ⟨W, hw, one⟩
    · exact ⟨W, hw, ((I.join_contains J W).1) one⟩
    · exact ⟨W, hw, ((I.join_contains J W).2) one⟩
  have tower : IsModificationPreserving V D.cover.blowupMap := by
    simpa only [Category.comp_id] using (IsModificationPreserving.id (W := V)).blowup D.cover D.finite unit
  refine ⟨D.cover.blowup, D.cover.blowupMap, D.lift, D.leftIdeal.unitLocus, D.rightIdeal.vanishingLocus,
    tower, D.pullback, D.leftFinite.isCompact_unitLocus (D.proper.2.1.2.source qc),
    D.rightIdeal.isClosed_vanishingLocus, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply (Set.ext_iff.mp D.right_on_open x).mpr
    change x.val ∉ J.unitLocus
    rw [ju]
    exact fun hz => Set.disjoint_left.mp noT ⟨x,hx,rfl⟩ (subE hz)
  · intro y hy
    by_contra hn
    exact Set.disjoint_left.mp D.disjoint hn hy
  · intro y hy hV
    have over : D.lift ≫ D.cover.blowupMap = v₀ := by
      simpa only [Category.id_comp] using D.pullback.w
    have full := (openPullback_properties D.pullback).2
    have inV : y ∈ D.cover.blowupMap.val.hom.base ⁻¹' Set.range v₀.val.hom.base :=
      ⟨⟨_,hV⟩,rfl⟩
    obtain ⟨z, rfl⟩ := full.ge inV
    have zg : z.val ∈ G := by
      rw [← iu]
      by_contra hn
      exact ((Set.ext_iff.mp D.left_on_open z).mpr hn) hy
    have eq := congrArg (fun f : Y.restrict V ⟶ Y => f.val.hom.base z) over
    exact eq.symm ▸ (subO zg).2

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y Z U E H M K : PointedMonoidScheme.{u}}

private theorem unique_over_fixed_open {f : X ⟶ Y} {O : Opens Y.toSheafedSpace}
    (iso : IsIsoOver f O) (a b : K ⟶ X) (eq : a ≫ f = b ≫ f)
    (sub : Set.range (b ≫ f).val.hom.base ⊆ O.carrier) : a = b := by
  obtain ⟨o,sq⟩ := iso
  obtain ⟨t,ht⟩ := factor_through_open (Y.ofRestrict O) (b ≫ f)
    (fun y hy => ⟨⟨y,sub hy⟩,rfl⟩)
  obtain ⟨a',ha,hat⟩ := sq.exists_lift a t (eq.trans ht.symm)
  obtain ⟨b',hb,hbt⟩ := sq.exists_lift b t ht.symm
  rw [Category.comp_id] at hat hbt
  rw [← ha,← hb,hat,hbt]

/-- A closed image is an isomorphism over an open model with a compatible
section, whenever the original morphism is an isomorphism over the part of
the preserved open meeting this model and that part is schematically dense. -/
theorem schematicImage_isPullback_over_model
    (f : X ⟶ Y) (sep : IsSeparated f) (V O : Opens Y.toSheafedSpace) (iso : IsIsoOver f O)
    (p : Z ⟶ Y) (v : Y.restrict V ⟶ Z) (pv : IsPullback v (𝟙 _) p (Y.ofRestrict V))
    (n : M ⟶ Z) [no : SheafedSpace.IsOpenImmersion n.val]
    (l : M ⟶ X) (over : l ≫ f = n ≫ p)
    (good : ∀ x : M.toSheafedSpace, (n ≫ p).val.hom.base x ∈ V → (n ≫ p).val.hom.base x ∈ O)
    (denseM : InjectiveOnSections (M.ofRestrict ((Opens.map (n ≫ p).val.hom.base).obj V)))
    (e : E ⟶ X) (a : E ⟶ Y.restrict V) (sqE : IsPullback e a f (Y.ofRestrict V))
    (d : E ⟶ H) (i : H ⟶ pullback f p) (ci : IsClosedImmersion i) (dense : InjectiveOnSections d)
    (fst : d ≫ i ≫ pullback.fst f p = e) (snd : d ≫ i ≫ pullback.snd f p = a ≫ v) :
    ∃ h : M ⟶ H, IsPullback h (𝟙 M) (i ≫ pullback.snd f p) n := by
  let D := (Opens.map (n ≫ p).val.hom.base).obj V
  let g := M.ofRestrict D
  let F := pullback.lift l n over
  let z := i ≫ pullback.snd f p
  have vhp : v ≫ p = Y.ofRestrict V := by simpa only [Category.id_comp] using pv.w
  obtain ⟨s, sV⟩ := factor_through_open (Y.ofRestrict V) (g ≫ n ≫ p)
    (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_, x.property⟩, rfl⟩)
  have toE : (g ≫ l) ≫ f = s ≫ Y.ofRestrict V := by rw [Category.assoc, over, sV]
  obtain ⟨m, me, ma⟩ := sqE.exists_lift (g ≫ l) s toE
  have vs : s ≫ v = g ≫ n := by
    obtain ⟨w, wv, ws⟩ := pv.exists_lift (g ≫ n) s (by rw [Category.assoc, sV])
    rw [Category.comp_id] at ws
    exact ws ▸ wv
  have agreement : (m ≫ d) ≫ i = g ≫ F := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, fst, F, pullback.lift_fst] using me
    · simp only [Category.assoc, snd, F, pullback.lift_snd]
      rw [← Category.assoc, ma, vs]
  obtain ⟨h, hf, _⟩ := denseM.factor_closed F i ci (m ≫ d) agreement
  have hn : h ≫ z = n := by change h ≫ i ≫ _ = _; rw [← Category.assoc,hf,pullback.lift_snd]
  let r := openBaseChangeFst z n
  let b := openBaseChangeSnd z n
  have sq := openBaseChange_isPullback z n
  obtain ⟨c, cr, cb⟩ := sq.exists_lift h (𝟙 M) (by simpa using hn)
  have cbcl := (isClosedImmersion_of_isIso (𝟙 M)).of_comp_separated c b
    ((ci.isProper.1.comp (sep.baseChange (IsPullback.of_hasPullback f p))).baseChange sq) cb
  let s₁ := openBaseChangeFst d r
  let s₂ := openBaseChangeSnd d r
  have sq' := openBaseChange_isPullback d r
  have dom := dense.restrict_open sq'
  have sr : s₁ ≫ d = s₂ ≫ r := sq'.w
  have rb : r ≫ z = b ≫ n := sq.w
  have zv : s₁ ≫ a ≫ v = s₂ ≫ b ≫ n := by
    calc
      _ = (s₁ ≫ d) ≫ z := by simp only [z, Category.assoc, snd]
      _ = _ := by rw [sr, Category.assoc, rb]
  have comm₁ : s₁ ≫ e ≫ f = s₂ ≫ b ≫ n ≫ p := by
    rw [sqE.w, ← vhp]
    simpa only [Category.assoc] using congrArg (· ≫ p) zv
  have xeq : s₁ ≫ e = (s₂ ≫ b) ≫ l := by
    apply unique_over_fixed_open iso
    · simpa only [Category.assoc, over] using comm₁
    · rintro _ ⟨x, rfl⟩
      change ((s₂ ≫ b) ≫ l ≫ f).val.hom.base x ∈ O
      rw [over]
      apply good ((s₂ ≫ b).val.hom.base x)
      have eqV : (s₂ ≫ b) ≫ n ≫ p = (s₁ ≫ a) ≫ Y.ofRestrict V := by
        simpa only [Category.assoc, ← sqE.w] using comm₁.symm
      exact (congrArg (fun m => (m : _ ⟶ Y).val.hom.base x) eqV).symm ▸
        ((s₁ ≫ a).val.hom.base x).property
  have : Mono i := ci.mono
  have : Mono c := cbcl.mono
  have mc : (s₂ ≫ b) ≫ c = s₂ := by
    apply sq.hom_ext
    · change ((s₂ ≫ b) ≫ c) ≫ r = s₂ ≫ r
      rw [Category.assoc, cr, ← sr]
      apply (cancel_mono i).mp
      rw [Category.assoc, hf]
      apply pullback.hom_ext
      · simpa only [Category.assoc, F, pullback.lift_fst, fst] using xeq.symm
      · simpa only [Category.assoc, F, pullback.lift_snd, snd] using zv.symm
    · change ((s₂ ≫ b) ≫ c) ≫ b = s₂ ≫ b
      rw [Category.assoc, cb, Category.comp_id]
  obtain ⟨inv, invc, _⟩ := dom.factor_closed (𝟙 _) c cbcl (s₂ ≫ b) (by simpa using mc)
  have : IsIso c := ⟨inv, (cancel_mono c).mp (by simp only [Category.assoc,invc,Category.comp_id,
    Category.id_comp]), invc⟩
  have left : IsPullback c (𝟙 M) b (𝟙 M) := IsPullback.of_horiz_isIso ⟨by simpa using cb⟩
  exact ⟨h, by simpa only [cr,Category.id_comp] using left.paste_horiz sq⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y A : PointedMonoidScheme.{u}}

/-- Base-changing an isomorphism over an open along a morphism taking a
prescribed open into it again yields an isomorphism over that open. -/
theorem IsIsoOver.baseChange_on_open {f : X ⟶ Y} {O : Opens Y.toSheafedSpace}
    (iso : IsIsoOver f O) (s : A ⟶ Y) (W : Opens A.toSheafedSpace)
    (sub : W.carrier ⊆ s.val.hom.base ⁻¹' O.carrier) : IsIsoOver (pullback.snd f s) W := by
  obtain ⟨v, sq⟩ := iso
  let o := A.ofRestrict W
  obtain ⟨w, wo⟩ := factor_through_open (Y.ofRestrict O) (o ≫ s)
    (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,sub x.property⟩,rfl⟩)
  have fac : (w ≫ v) ≫ f = o ≫ s := by
    rw [Category.assoc, sq.w, Category.id_comp, wo]
  let l := pullback.lift (w ≫ v) o fac
  refine ⟨l, IsPullback.of_isLimit' ⟨by simp [l,o]⟩ ?_⟩
  apply PullbackCone.isLimitAux'
  intro c
  refine ⟨c.snd, ?_, Category.comp_id _, fun {m} _ eq => (Category.comp_id m).symm.trans eq⟩
  apply pullback.hom_ext
  · change (c.snd ≫ l) ≫ pullback.fst f s = _
    simp only [Category.assoc, l, pullback.lift_fst]
    apply unique_over_fixed_open ⟨v,sq⟩
    · simp only [Category.assoc, sq.w, Category.id_comp, wo, pullback.condition]
      simpa only [Category.assoc] using congrArg (· ≫ s) c.condition.symm
    · rintro _ ⟨x,rfl⟩
      have h : (c.fst ≫ pullback.fst f s) ≫ f = c.snd ≫ o ≫ s := by
        simpa only [Category.assoc, pullback.condition] using congrArg (· ≫ s) c.condition
      exact (congrArg (fun t : c.pt ⟶ Y => t.val.hom.base x) h).symm ▸
        sub ((c.snd.val.hom.base x).property)
  · change (c.snd ≫ l) ≫ pullback.snd f s = _
    simpa only [Category.assoc, l, pullback.lift_snd] using c.condition.symm

private theorem compact_restriction {S : PointedMonoidScheme.{u}} (N : Opens S.toSheafedSpace)
    (hn : IsCompact N.carrier) : IsQuasiCompactScheme (S.restrict N) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hn
  exact isCompact_univ (X := N)

private theorem dense_restriction_of_boundary {S : PointedMonoidScheme.{u}}
    (W : Opens S.toSheafedSpace) (h : HasCancellableBoundary S W) :
    InjectiveOnSections (S.ofRestrict W) := by
  let i := S.ofRestrict W
  have hi : SheafedSpace.IsOpenImmersion i.val := ofRestrict_isOpenImmersion _ _
  have eq : (⟨Set.range i.val.hom.base,hi.base_open.isOpen_range⟩ : Opens S.toSheafedSpace) = W :=
    SetLike.ext' Subtype.range_coe
  exact (HasCancellableBoundary.isSchematicallyDense i (eq.symm ▸ h)).2

/-- A modification preserving the full open, with a local section over the
required neighborhood. The intersection of the neighborhood with the original
open is schematically dense. -/
private theorem exists_local_model_near_closure (f : X ⟶ Y) (hf : IsProper f)
    (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (V : Opens Y.toSheafedSpace) (cV : IsCompact V.carrier) (T : Set V) (closed : IsClosed T)
    (O : Opens Y.toSheafedSpace) (sub : (Subtype.val '' T : Set Y.toSheafedSpace) ⊆ O)
    (iso : IsIsoOver f O) :
    ∃ (B : PointedMonoidScheme.{u}) (p : B ⟶ Y) (v : Y.restrict V ⟶ B)
      (M : PointedMonoidScheme.{u}) (n : M ⟶ B) (l : M ⟶ X),
      IsModificationPreserving V p ∧ IsPullback v (𝟙 _) p (Y.ofRestrict V) ∧
      SheafedSpace.IsOpenImmersion n.val ∧ l ≫ f = n ≫ p ∧
      closure (v.val.hom.base '' T) ⊆ Set.range n.val.hom.base ∧
      (∀ x : M.toSheafedSpace, (n ≫ p).val.hom.base x ∈ V → (n ≫ p).val.hom.base x ∈ O) ∧
      InjectiveOnSections (M.ofRestrict ((Opens.map (n ≫ p).val.hom.base).obj V)) := by
  obtain ⟨B₁,p₁,v₁,N,C,tower₁,sq₁,cN,clC,tC,csub,good⟩ :=
    exists_separated_closure_neighborhood qc qs V cV T closed O sub
  let A := B₁.restrict N
  let n₀ := B₁.ofRestrict N
  let s := n₀ ≫ p₁
  let V₁ := (Opens.map p₁.val.hom.base).obj V
  let W := (Opens.map s.val.hom.base).obj V
  let F := pullback.snd f s
  have pr₁ := tower₁.proper_and_isoOver.1
  have cB₁ := pr₁.2.1.2.source qc
  have qsB₁ := pr₁.1.isQuasiSeparated.source qs
  have cA := compact_restriction N cN
  have qsA := (isSeparated_of_mono n₀).isQuasiSeparated.source qsB₁
  have cV₁ : IsCompact V₁.carrier := pr₁.2.1.2 _ V.isOpen cV
  have cW : IsCompact W.carrier := (qsB₁.isQuasiCompact_open n₀ (Subtype.range_coe.symm ▸ cN))
    _ V₁.isOpen cV₁
  have prF : IsProper F := hf.baseChange (IsPullback.of_hasPullback f s)
  have localIso : IsIsoOver F W := iso.baseChange_on_open s W fun x hx => good x.val x.property hx
  obtain ⟨M,q,Z,j,k,tower,bdry,strict,openK⟩ :=
    exists_open_strictTransform_modification F prF.1 prF.2.1 cA qsA W cW localIso
  let t := k ≫ pullback.snd F q
  have it : IsIso t := strict.isIso_of_open_proper prF openK W Subtype.range_coe bdry
  let l : M ⟶ X := inv t ≫ k ≫ pullback.fst F q ≫ pullback.fst f s
  have lf : l ≫ f = q ≫ s := by
    change (inv t ≫ k ≫ pullback.fst F q ≫ pullback.fst f s) ≫ f = _
    simp only [Category.assoc, pullback.condition]
    change inv t ≫ k ≫ pullback.fst F q ≫ F ≫ s = _
    rw [pullback.condition_assoc]
    change inv t ≫ (k ≫ pullback.snd F q) ≫ q ≫ s = _
    exact IsIso.inv_hom_id_assoc t _
  obtain ⟨B,r,n,global,sqN,hn⟩ :=
    tower.exists_extension_from_open n₀ cA cB₁ qsB₁ V₁ cV₁
  have total := tower₁.comp global
  obtain ⟨v,sqV⟩ := total.proper_and_isoOver.2
  have cmp : n ≫ (r ≫ p₁) = q ≫ s := by simp only [s, ← Category.assoc, sqN.w]
  have vr : v ≫ r = v₁ := by
    obtain ⟨a, av, aid⟩ := sq₁.exists_lift (v ≫ r) (𝟙 _) (by
      simpa only [Category.assoc] using sqV.w)
    rw [Category.comp_id] at aid
    simpa only [aid,Category.id_comp] using av.symm
  refine ⟨B,r ≫ p₁,v,M,n,l,total,sqV,hn,lf.trans cmp.symm,?_,?_,?_⟩
  · have rb : Set.range n.val.hom.base = r.val.hom.base ⁻¹' N.carrier := by
      rw [(openPullback_properties sqN).2]
      exact congrArg (Set.preimage r.val.hom.base) (show Set.range n₀.val.hom.base = N.carrier from Subtype.range_coe)
    rw [rb]
    apply (closure_minimal (t := r.val.hom.base ⁻¹' C) ?_
      (clC.preimage r.val.hom.base.hom.continuous)).trans (Set.preimage_mono csub)
    rintro _ ⟨x,hx,rfl⟩
    change (v ≫ r).val.hom.base x ∈ C
    rw [vr]
    exact tC ⟨x,hx,rfl⟩
  · intro x
    rw [cmp]
    exact good (q.val.hom.base x).val (q.val.hom.base x).property
  · rw [cmp]
    exact dense_restriction_of_boundary _ bdry

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y E V' : PointedMonoidScheme.{u}}

/-- Lemma 4.15. A proper map which is an isomorphism on a neighborhood of
a closed subset of a quasi-compact open admits a finite modification preserving
the whole open. Its strict transform is an isomorphism on a neighborhood of the
ordinary closure of that subset. The transforming source is the full inverse
image of the preserved open in the original source. -/
theorem exists_isomorphism_near_closure (f : X ⟶ Y) (hf : IsProper f)
    (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (V : Opens Y.toSheafedSpace) (cV : IsCompact V.carrier) (T : Set V) (closed : IsClosed T)
    (O : Opens Y.toSheafedSpace) (sub : (Subtype.val '' T : Set Y.toSheafedSpace) ⊆ O)
    (iso : IsIsoOver f O) (e : E ⟶ X) (a : E ⟶ Y.restrict V)
    (sqE : IsPullback e a f (Y.ofRestrict V)) :
    ∃ (B : PointedMonoidScheme.{u}) (p : B ⟶ Y) (v : Y.restrict V ⟶ B)
      (H : PointedMonoidScheme.{u}) (d : E ⟶ H) (i : H ⟶ pullback f p) (N : Opens B.toSheafedSpace),
      IsModificationPreserving V p ∧ IsPullback v (𝟙 _) p (Y.ofRestrict V) ∧
      IsSchematicImage (d ≫ i) d i ∧ InjectiveOnSections d ∧
      d ≫ i ≫ pullback.fst _ _ = e ∧ d ≫ i ≫ pullback.snd _ _ = a ≫ v ∧
      closure (v.val.hom.base '' T) ⊆ N ∧ IsIsoOver (i ≫ pullback.snd _ _) N := by
  obtain ⟨B,p,v,M,n,l,tower,sqV,hn,over,cl,good,denseM⟩ :=
    exists_local_model_near_closure f hf qc qs V cV T closed O sub iso
  have vopen := (openPullback_properties sqV).1
  have vp : v ≫ p = Y.ofRestrict V := by simpa only [Category.id_comp] using sqV.w
  have square : e ≫ f = (a ≫ v) ≫ p := by rw [Category.assoc, vp, sqE.w]
  let F := pullback.lift e (a ≫ v) square
  have qsv := tower.proper_and_isoOver.1.1.isQuasiSeparated.source qs
  have rangev : IsCompact (Set.range v.val.hom.base) := by
    rw [← Set.image_univ]
    exact (compact_restriction V cV).image v.val.hom.base.hom.continuous
  have qcF : IsQuasiCompact F :=
    ((hf.2.1.2.baseChange sqE).comp (qsv.isQuasiCompact_open v rangev)).of_comp_separated
      F (pullback.snd f p) (hf.1.baseChange (IsPullback.of_hasPullback f p)) (pullback.lift_snd ..)
  obtain ⟨H,d,i,img,dom⟩ := exists_schematicImage F qcF
  have fst : d ≫ i ≫ pullback.fst f p = e := by rw [← Category.assoc,img.fac,pullback.lift_fst]
  have snd : d ≫ i ≫ pullback.snd f p = a ≫ v := by rw [← Category.assoc,img.fac,pullback.lift_snd]
  obtain ⟨h,pb⟩ := schematicImage_isPullback_over_model f hf.1 V O iso p v sqV n l over good
    denseM e a sqE d i img.closed dom fst snd
  let N : Opens B.toSheafedSpace := ⟨Set.range n.val.hom.base,hn.base_open.isOpen_range⟩
  obtain ⟨u,un⟩ := exists_open_iso_of_range n N rfl
  have uin : u.inv ≫ n = B.ofRestrict N := by rw [← un]; simp
  exact ⟨B,p,v,H,d,i,N,tower,sqV,img.fac.symm ▸ img,dom,fst,snd,cl,
    u.inv ≫ h,uin ▸ (IsPullback.id_vert u.inv).paste_horiz pb⟩

/-- Lemma 4.15 with the preserved open given by an arbitrary open immersion. -/
theorem exists_isomorphism_near_closure_of_open (f : X ⟶ Y) (hf : IsProper f)
    (qc : IsQuasiCompactScheme Y) (qs : IsQuasiSeparatedScheme Y)
    (v₀ : V' ⟶ Y) [hv : SheafedSpace.IsOpenImmersion v₀.val] (cV : IsQuasiCompactScheme V')
    (T : Set V'.toSheafedSpace) (closed : IsClosed T) (O : Opens Y.toSheafedSpace)
    (sub : v₀.val.hom.base '' T ⊆ O.carrier) (iso : IsIsoOver f O)
    (e : E ⟶ X) (a : E ⟶ V') (sqE : IsPullback e a f v₀) :
    let V : Opens Y.toSheafedSpace := ⟨Set.range v₀.val.hom.base,hv.base_open.isOpen_range⟩
    ∃ (B : PointedMonoidScheme.{u}) (p : B ⟶ Y) (v : V' ⟶ B)
      (H : PointedMonoidScheme.{u}) (d : E ⟶ H) (i : H ⟶ pullback f p) (N : Opens B.toSheafedSpace),
      IsModificationPreserving V p ∧ IsPullback v (𝟙 _) p v₀ ∧
      IsSchematicImage (d ≫ i) d i ∧ InjectiveOnSections d ∧
      d ≫ i ≫ pullback.fst _ _ = e ∧ d ≫ i ≫ pullback.snd _ _ = a ≫ v ∧
      closure (v.val.hom.base '' T) ⊆ N ∧ IsIsoOver (i ≫ pullback.snd _ _) N := by
  let V : Opens Y.toSheafedSpace := ⟨Set.range v₀.val.hom.base,hv.base_open.isOpen_range⟩
  obtain ⟨u,eq⟩ := exists_open_iso_of_range v₀ V rfl
  let T' := u.inv.val.hom.base ⁻¹' T
  have ct : IsClosed T' := closed.preimage u.inv.val.hom.base.hom.continuous
  have tsub : (Subtype.val '' T' : Set Y.toSheafedSpace) ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    apply sub
    refine ⟨u.inv.val.hom.base x,hx,?_⟩
    have comp : u.inv ≫ v₀ = Y.ofRestrict V := by rw [← eq]; simp
    exact congrArg (fun k : Y.restrict V ⟶ Y => k.val.hom.base x) comp
  have cc : IsCompact V.carrier := by
    change IsCompact (Set.range v₀.val.hom.base)
    rw [← Set.image_univ]
    exact cV.image v₀.val.hom.base.hom.continuous
  have sq : IsPullback e (a ≫ u.hom) f (Y.ofRestrict V) :=
    sqE.of_iso (Iso.refl _) (Iso.refl _) u (Iso.refl _)
      (by simp) (by simp) (by simp) (by simpa using eq.symm)
  obtain ⟨B,p,v,H,d,i,N,tower,over,img,dom,fst,snd,cl,io⟩ :=
    exists_isomorphism_near_closure f hf qc qs V cc T' ct O tsub iso e (a ≫ u.hom) sq
  refine ⟨B,p,u.hom ≫ v,H,d,i,N,tower,eq ▸ (IsPullback.id_vert u.hom).paste_horiz over,
    img,dom,fst,by simpa only [Category.assoc] using snd,?_,io⟩
  apply (closure_mono ?_).trans cl
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨u.hom.val.hom.base x, ?_, rfl⟩
  change (u.hom ≫ u.inv).val.hom.base x ∈ T
  rw [u.hom_inv_id]
  exact hx

end NagataVerification.PointedMonoidScheme
