import NagataVerification.Proposition4_16Models
import NagataVerification.Proposition4_16Extensions
import NagataVerification.Proposition4_16Valuations

set_option linter.style.header false

/-! # Proposition 4.16 — choosing and comparing the two neighborhoods -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X S U V : PointedMonoidScheme.{u}} {f : X ⟶ S} {a : U ⟶ X} {b : V ⟶ X}

attribute [local instance] BinaryGraphExtension.open_j BinaryGraphExtension.open_i

namespace BinaryGraphExtension

/-- The closed subset of the extension locus excluded by a given source chart. -/
def excluded (E : BinaryGraphExtension f a) (b : V ⟶ X) : Set E.V.toSheafedSpace :=
  E.ψ.val.hom.base ⁻¹' (Set.range b.val.hom.base)ᶜ

theorem excluded_isClosed (E : BinaryGraphExtension f a) (b : V ⟶ X)
    [hb : SheafedSpace.IsOpenImmersion b.val] : IsClosed (E.excluded b) :=
  hb.base_open.isOpen_range.isClosed_compl.preimage E.ψ.val.hom.base.hom.continuous

theorem range_chart_avoids (E : BinaryGraphExtension f a)
    [ha : SheafedSpace.IsOpenImmersion a.val] :
    Disjoint (Set.range (E.j ≫ E.i).val.hom.base) (E.boundaryClosure a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ hit
  have mem : E.j.val.hom.base s ∈ E.i.val.hom.base ⁻¹' closure (E.i.val.hom.base '' E.excluded a) := hit
  rw [← E.open_i.base_open.isEmbedding.closure_eq_preimage_closure_image, (E.excluded_isClosed a).closure_eq] at mem
  have eq : E.ψ.val.hom.base (E.j.val.hom.base s) = a.val.hom.base s :=
    congrArg (fun v : U ⟶ X => v.val.hom.base s) (E.square.w.trans (Category.id_comp _))
  exact mem ⟨s,eq.symm⟩

theorem neighborhoods_input (E : BinaryGraphExtension f a)
    [ha : SheafedSpace.IsOpenImmersion a.val] (b : V ⟶ X)
    (cS : IsQuasiCompactScheme S) (cU : IsQuasiCompactScheme U)
    (disj : Disjoint (E.boundaryClosure b) (E.boundaryClosure a)) :
    IsCompact (Set.range (E.j ≫ E.i).val.hom.base ∪ E.boundaryClosure b) ∧
    Disjoint (Set.range (E.j ≫ E.i).val.hom.base ∪ E.boundaryClosure b) (E.boundaryClosure a) := by
  let : CompactSpace E.Y.toSheafedSpace := ⟨E.proper_y.2.1.2.source cS⟩
  have c : IsCompact (Set.range (E.j ≫ E.i).val.hom.base) := by
    rw [← Set.image_univ]; exact cU.image (E.j ≫ E.i).val.hom.base.hom.continuous
  exact ⟨c.union isClosed_closure.isCompact, disjoint_sup_left.mpr ⟨E.range_chart_avoids,disj⟩⟩

theorem factor_neighborhood (E : BinaryGraphExtension f a)
    (N : Opens E.Y.toSheafedSpace) (inc : Set.range (E.j ≫ E.i).val.hom.base ⊆ N) :
    ∃ r : U ⟶ E.Y.restrict N, SheafedSpace.IsOpenImmersion r.val ∧ r ≫ E.Y.ofRestrict N = E.j ≫ E.i := by
  have : SheafedSpace.IsOpenImmersion (E.j ≫ E.i).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (E.j.val ≫ E.i.val))
  apply IsOpenImmersion.factor_through
  change _ ⊆ Set.range (Subtype.val : N → E.Y.toSheafedSpace)
  rwa [Subtype.range_coe]

noncomputable def neighborhoodPiece (E : BinaryGraphExtension f a)
    [ha : SheafedSpace.IsOpenImmersion a.val] (N : Opens E.Y.toSheafedSpace)
    (inc : Set.range (E.j ≫ E.i).val.hom.base ⊆ N) : BinaryCompactificationPiece f where
  chart := U
  model := E.Y
  neighborhood := E.Y.restrict N
  inSource := a
  inOpen := (E.factor_neighborhood N inc).choose
  inModel := E.Y.ofRestrict N
  toBase := E.y
  source_open := ha
  chart_open := (E.factor_neighborhood N inc).choose_spec.1
  neighborhood_open := ofRestrict_isOpenImmersion _ _
  proper := E.proper_y
  over := by
    rw [← Category.assoc, (E.factor_neighborhood N inc).choose_spec.2,
      Category.assoc,← E.over,← Category.assoc,E.square.w,Category.id_comp]

theorem neighborhood_closed (E : BinaryGraphExtension f a)
    [ha : SheafedSpace.IsOpenImmersion a.val] (N : Opens E.Y.toSheafedSpace)
    (inc : Set.range (E.j ≫ E.i).val.hom.base ⊆ N)
    (avoids : (N : Set _) ⊆ (E.boundaryClosure a)ᶜ) : (E.neighborhoodPiece N inc).HasClosedOverlap := by
  let P := E.neighborhoodPiece N inc
  have hj : SheafedSpace.IsOpenImmersion (show P.chart ⟶ E.V from E.j).val := E.open_j
  have compare : P.inOpen ≫ P.inModel = E.j ≫ E.i := (E.factor_neighborhood N inc).choose_spec.2
  refine P.hasClosedOverlap_of_extension_graph E.i E.j compare.symm (E.boundaryClosure a) ?_ ?_
    _ E.closed ?_ (pullback.lift_snd _ _ _)
  · intro t miss
    apply subset_closure
    refine ⟨t,?_,rfl⟩
    change t ∉ E.ψ.val.hom.base ⁻¹' Set.range a.val.hom.base
    rwa [← (openPullback_properties E.square).2]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨v,rfl⟩
    exact avoids v.property
  · change E.j ≫ pullback.lift E.ψ E.i E.over ≫ pullback.fst f E.y = a
    rw [pullback.lift_fst, E.square.w, Category.id_comp]

theorem exclusive (E : BinaryGraphExtension f a) (F : BinaryGraphExtension f b)
    [ha : SheafedSpace.IsOpenImmersion a.val] [hb : SheafedSpace.IsOpenImmersion b.val]
    (N : Opens E.Y.toSheafedSpace) (M : Opens F.Y.toSheafedSpace)
    (inc : Set.range (E.j ≫ E.i).val.hom.base ⊆ N) (inc' : Set.range (F.j ≫ F.i).val.hom.base ⊆ M)
    (closed : E.boundaryClosure b ⊆ N) :
    (E.neighborhoodPiece N inc).ContainsExclusiveClosure (F.neighborhoodPiece M inc') := by
  change closure (((E.factor_neighborhood N inc).choose ≫ E.Y.ofRestrict N).val.hom.base ''
    (a.val.hom.base ⁻¹' (Set.range b.val.hom.base)ᶜ)) ⊆ Set.range (Subtype.val : N → E.Y.toSheafedSpace)
  rw [Subtype.range_coe, (E.factor_neighborhood N inc).choose_spec.2]
  apply Set.Subset.trans (closure_mono _) closed
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨E.j.val.hom.base v,?_,rfl⟩
  have eq := congrArg (fun t : U ⟶ X => t.val.hom.base v) (E.square.w.trans (Category.id_comp _))
  exact (eq ▸ hv : E.ψ.val.hom.base (E.j.val.hom.base v) ∉ Set.range b.val.hom.base)

end BinaryGraphExtension

/-- A closed comparison with its dense open equal to the product of extensions. -/
structure BinaryGraphComparison (E : BinaryGraphExtension f a) (F : BinaryGraphExtension f b) where
  H : PointedMonoidScheme.{u}
  k : H ⟶ pullback E.y F.y
  d : pullback E.ψ F.ψ ⟶ H
  closed : IsClosedImmersion k
  dense : InjectiveOnSections d
  left : d ≫ k ≫ pullback.fst _ _ = pullback.fst _ _ ≫ E.i
  right : d ≫ k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ F.i

namespace BinaryGraphComparison
variable {E : BinaryGraphExtension f a} {F : BinaryGraphExtension f b}

noncomputable abbrev p (D : BinaryGraphComparison E F) := D.k ≫ pullback.fst E.y F.y
noncomputable abbrev q (D : BinaryGraphComparison E F) := D.k ≫ pullback.snd E.y F.y

theorem exists_comparison (E : BinaryGraphExtension f a) (F : BinaryGraphExtension f b)
    (cX : IsQuasiCompactScheme X) (qs : IsQuasiSeparatedScheme S) :
    Nonempty (BinaryGraphComparison E F) := by
  have ci : IsQuasiCompact E.i := (E.proper_y.1.isQuasiSeparated.source qs).isQuasiCompact_open _ (by
    rw [← Set.image_univ]; exact (E.proper_ψ.2.1.2.source cX).image E.i.val.hom.base.hom.continuous)
  obtain ⟨H,d,k,img,dense,_,_,l,r⟩ := exists_binary_graph_model f E.y F.y E.proper_y F.proper_y
    E.i ci F.i E.ψ F.ψ F.proper_ψ E.over.symm F.over.symm _ E.closed (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) _ F.closed (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  exact ⟨⟨H,k,d,img.closed,dense.2,l.w,r.w⟩⟩

theorem leftOpen (D : BinaryGraphComparison E F) :
    IsPullback D.d (pullback.fst E.ψ F.ψ) D.p E.i :=
  binary_graph_inverseImage f E.y F.y (.of_hasPullback _ _) E.i F.i E.ψ F.ψ E.over.symm
    _ F.closed (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
    D.dense D.closed D.left D.right

theorem rightOpen (D : BinaryGraphComparison E F) :
    IsPullback D.d (pullback.snd E.ψ F.ψ) D.q F.i :=
  binary_graph_inverseImage f F.y E.y (IsPullback.of_hasPullback _ _).flip F.i E.i F.ψ E.ψ F.over.symm
    _ E.closed (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _).flip
    D.dense D.closed D.right D.left

theorem proper_left (D : BinaryGraphComparison E F) : IsProper D.p :=
  D.closed.isProper.comp (F.proper_y.baseChange (IsPullback.of_hasPullback _ _).flip)

/-- If the comparison is an isomorphism about the first excluded closure,
the inverse images of the two excluded closures are disjoint. -/
theorem disjoint_excluded (D : BinaryGraphComparison E F)
    {N : Opens E.Y.toSheafedSpace} (near : E.boundaryClosure a ⊆ N)
    (iso : IsIsoOver D.p N) (sep : Disjoint (F.boundaryClosure a) (F.boundaryClosure b)) :
    Disjoint (D.p.val.hom.base ⁻¹' E.boundaryClosure a) (D.q.val.hom.base ⁻¹' F.boundaryClosure b) := by
  apply disjoint_binary_boundary_preimages D.q iso _ near _ _ _ sep
  rintro t ⟨v,hv,hit⟩
  have inOpen : t ∈ Set.range D.d.val.hom.base :=
    (openPullback_properties D.leftOpen).2 ▸ (show D.p.val.hom.base t ∈ Set.range E.i.val.hom.base from
      ⟨v,hit⟩)
  obtain ⟨w,rfl⟩ := inOpen
  have left := congrArg (fun k => (k : pullback E.ψ F.ψ ⟶ E.Y).val.hom.base w) D.left
  have right := congrArg (fun k => (k : pullback E.ψ F.ψ ⟶ F.Y).val.hom.base w) D.right
  have ew : (pullback.fst E.ψ F.ψ).val.hom.base w = v :=
    E.open_i.base_open.injective (left.symm.trans hit.symm)
  refine ⟨(pullback.snd E.ψ F.ψ).val.hom.base w,?_,right.symm⟩
  have wx := congrArg (fun k => (k : pullback E.ψ F.ψ ⟶ X).val.hom.base w)
    (pullback.condition (f := E.ψ) (g := F.ψ))
  change E.ψ.val.hom.base ((pullback.fst E.ψ F.ψ).val.hom.base w) =
    F.ψ.val.hom.base ((pullback.snd E.ψ F.ψ).val.hom.base w) at wx
  change F.ψ.val.hom.base ((pullback.snd E.ψ F.ψ).val.hom.base w) ∉ Set.range a.val.hom.base
  rw [← wx, ew]
  exact hv

/-- The product of the two original source charts maps to the comparison
with the designated open chart maps as its projections. -/
theorem exists_common_chart (D : BinaryGraphComparison E F) :
    ∃ l : pullback a b ⟶ D.H,
      l ≫ D.k ≫ pullback.fst E.y F.y = pullback.fst a b ≫ E.j ≫ E.i ∧
      l ≫ D.k ≫ pullback.snd E.y F.y = pullback.snd a b ≫ F.j ≫ F.i := by
  have w : (pullback.fst a b ≫ E.j) ≫ E.ψ = (pullback.snd a b ≫ F.j) ≫ F.ψ := by
    rw [Category.assoc,E.square.w,Category.id_comp,pullback.condition,Category.assoc,F.square.w,
      Category.id_comp]
  let t := pullback.lift _ _ w
  refine ⟨t ≫ D.d,?_,?_⟩
  · rw [Category.assoc,D.left,← Category.assoc,show t ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
      Category.assoc]
  · rw [Category.assoc,D.right,← Category.assoc,show t ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
      Category.assoc]

end BinaryGraphComparison
end NagataVerification.PointedMonoidScheme
