import NagataVerification.Proposition4_16Preparation
import NagataVerification.Lemma4_14

set_option linter.style.header false

/-! # Proposition 4.16 — making the two excluded boundaries disjoint on the comparison -/

namespace NagataVerification.PointedMonoidScheme.BinaryGraphComparison

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X S U V : PointedMonoidScheme.{u}} {f : X ⟶ S} {a : U ⟶ X} {b : V ⟶ X}
variable {E : BinaryGraphExtension f a} {F : BinaryGraphExtension f b}
attribute [local instance] BinaryGraphExtension.open_i BinaryGraphExtension.open_j

/-- Above the part of the first extension mapping into the second source
chart the comparison projection is already an isomorphism. This open
contains the boundary excluded from the first source chart. -/
theorem exists_isoOpen_around_excluded (D : BinaryGraphComparison E F)
    [SheafedSpace.IsOpenImmersion b.val]
    (cover : ∀ x : X.toSheafedSpace,
      x ∈ Set.range a.val.hom.base ∨ x ∈ Set.range b.val.hom.base) :
    ∃ O : Opens E.Y.toSheafedSpace, E.i.val.hom.base '' E.excluded a ⊆ O ∧ IsIsoOver D.p O := by
  let v := openBaseChangeFst E.ψ b
  let u := openBaseChangeSnd E.ψ b
  let w := v ≫ E.i
  have ow : SheafedSpace.IsOpenImmersion w.val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (v.val ≫ E.i.val))
  have sq : IsPullback v u E.ψ b := openBaseChange_isPullback _ _
  obtain ⟨t,tp⟩ := isPullback_binary_graph_over_open D.leftOpen
    (IsPullback.of_hasPullback E.ψ F.ψ) F.square v u sq.w
  refine ⟨⟨Set.range w.val.hom.base,ow.base_open.isOpen_range⟩,?_,isIsoOver_range_of_pullback tp⟩
  rintro _ ⟨v₁,hv,rfl⟩
  have hit : v₁ ∈ Set.range v.val.hom.base :=
    (openPullback_properties sq).2 ▸ ((cover (E.ψ.val.hom.base v₁)).resolve_left hv)
  obtain ⟨t,rfl⟩ := hit
  exact ⟨t,rfl⟩

/-- A closed transform on the changed base gives a new comparison in the
product of the two proper models. The new first projection agrees with that
of the closed transform. -/
theorem comparison_after_modification (D : BinaryGraphComparison E F)
    {Y' : PointedMonoidScheme.{u}} (p : Y' ⟶ E.Y) (hp : IsProper p) (v : E.V ⟶ Y')
    (over : IsPullback v (𝟙 E.V) p E.i) {H : PointedMonoidScheme.{u}}
    (d : pullback E.ψ F.ψ ⟶ H) (k : H ⟶ pullback D.p p)
    (closed : IsClosedImmersion k) (dense : InjectiveOnSections d)
    (first : d ≫ k ≫ pullback.fst _ _ = D.d) (second : d ≫ k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ v) :
    let E' := E.changeModel p hp v over.flip
    ∃ D' : BinaryGraphComparison E' F, ∃ e : D'.H ≅ H, e.hom ≫ k ≫ pullback.snd _ _ = D'.p := by
  let E' := E.changeModel p hp v over.flip
  obtain ⟨h, hc, hl, hr⟩ := closed_after_change_left p
    (IsPullback.of_hasPullback E.y F.y) (IsPullback.of_hasPullback (p ≫ E.y) F.y)
    D.k D.closed rfl (IsPullback.of_hasPullback D.p p)
  let graph := k ≫ h
  have left : d ≫ graph ≫ pullback.fst (p ≫ E.y) F.y = pullback.fst E.ψ F.ψ ≫ v := by
    simpa only [graph,Category.assoc,hl] using second
  have right : d ≫ graph ≫ pullback.snd (p ≫ E.y) F.y = pullback.snd E.ψ F.ψ ≫ F.i := by
    change d ≫ (k ≫ h) ≫ pullback.snd (p ≫ E.y) F.y = _
    rw [Category.assoc,hr,← Category.assoc k,← Category.assoc d,first,D.right]
  let ret : BinaryGraphComparison E' F := ⟨H,graph,d,closed.comp hc,dense,left,right⟩
  refine ⟨ret,Iso.refl H,?_⟩
  change (𝟙 H) ≫ k ≫ pullback.snd D.p p = (k ≫ h) ≫ pullback.fst (p ≫ E.y) F.y
  rw [Category.id_comp,Category.assoc,hl]

private theorem isoOver_of_source_iso {A B Y : PointedMonoidScheme.{u}}
    {p : A ⟶ Y} {q : B ⟶ Y} (e : A ≅ B) (h : e.hom ≫ q = p)
    {N : Opens Y.toSheafedSpace} (hq : IsIsoOver q N) : IsIsoOver p N := by
  obtain ⟨v,hv⟩ := hq
  have over : IsPullback (v ≫ e.inv) (𝟙 _) e.hom v := by
    apply IsPullback.of_vert_isIso
    constructor
    simp
  exact ⟨v ≫ e.inv,by simpa only [Category.id_comp,h] using over.paste_vert hv⟩

/-- Modification of the first proper model makes the two excluded boundaries
have disjoint inverse images on the closed graph comparison. -/
theorem exists_disjoint_comparison (E : BinaryGraphExtension f a) (F : BinaryGraphExtension f b)
    [ha : SheafedSpace.IsOpenImmersion a.val] [hb : SheafedSpace.IsOpenImmersion b.val]
    (qcX : IsQuasiCompactScheme X) (qc : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S)
    (cover : ∀ x : X.toSheafedSpace,
      x ∈ Set.range a.val.hom.base ∨ x ∈ Set.range b.val.hom.base)
    (sepE : Disjoint (E.boundaryClosure b) (E.boundaryClosure a))
    (sepF : Disjoint (F.boundaryClosure a) (F.boundaryClosure b)) :
    ∃ (E' : BinaryGraphExtension f a) (D : BinaryGraphComparison E' F),
      Disjoint (E'.boundaryClosure b) (E'.boundaryClosure a) ∧
      Disjoint (D.p.val.hom.base ⁻¹' E'.boundaryClosure a) (D.q.val.hom.base ⁻¹' F.boundaryClosure b) := by
  obtain ⟨D⟩ := exists_comparison E F qcX qs
  obtain ⟨O,hit,iso⟩ := D.exists_isoOpen_around_excluded cover
  obtain ⟨Y',p,v,H,d,k,N,modif,over,img,dense,left,right,near,iso'⟩ :=
    exists_isomorphism_near_closure_of_open D.p D.proper_left (E.proper_y.2.1.2.source qc)
      (E.proper_y.1.isQuasiSeparated.source qs) E.i (E.proper_ψ.2.1.2.source qcX)
      (E.excluded a) (E.excluded_isClosed a) O hit iso D.d (pullback.fst _ _) D.leftOpen
  let hp := modif.proper_and_isoOver.1
  let E' := E.changeModel p hp v over.flip
  obtain ⟨D',e,hp'⟩ := D.comparison_after_modification p hp v over d k img.closed dense left right
  have sep : Disjoint (E'.boundaryClosure b) (E'.boundaryClosure a) := by
    apply (sepE.preimage p.val.hom.base).mono
    · exact E.changeModel_boundaryClosure_subset p hp v over.flip b
    · exact E.changeModel_boundaryClosure_subset p hp v over.flip a
  exact ⟨E',D',sep,D'.disjoint_excluded near (isoOver_of_source_iso e hp' iso') sepF⟩

end NagataVerification.PointedMonoidScheme.BinaryGraphComparison
