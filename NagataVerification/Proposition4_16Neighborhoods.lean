import NagataVerification.Proposition4_16Preparation

set_option linter.style.header false

/-! # Compact neighborhoods for the two proper graph extensions

The comparison scheme is covered by the inverse images of the two chosen
neighborhoods. Each contains the exclusive closure for its source chart, and
its mixed overlap is the open restriction of a closed graph.
-/

namespace NagataVerification.PointedMonoidScheme.BinaryGraphComparison

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
variable {X S U V : PointedMonoidScheme.{u}} {f : X ⟶ S} {a : U ⟶ X} {b : V ⟶ X}
variable {E : BinaryGraphExtension f a} {F : BinaryGraphExtension f b}

/-- Construct the compatible neighborhoods for binary compactification from
the two disjoint boundaries and their disjoint inverse images in the comparison. -/
theorem exists_prepared_compactification (D : BinaryGraphComparison E F)
    [ha : SheafedSpace.IsOpenImmersion a.val] [hb : SheafedSpace.IsOpenImmersion b.val]
    (cS : IsQuasiCompactScheme S) (cU : IsQuasiCompactScheme U) (cV : IsQuasiCompactScheme V)
    (cover : ∀ x : X.toSheafedSpace, x ∈ Set.range a.val.hom.base ∨ x ∈ Set.range b.val.hom.base)
    (left : Disjoint (E.boundaryClosure b) (E.boundaryClosure a))
    (right : Disjoint (F.boundaryClosure a) (F.boundaryClosure b))
    (exclude : Disjoint (D.p.val.hom.base ⁻¹' E.boundaryClosure a)
      (D.q.val.hom.base ⁻¹' F.boundaryClosure b)) :
    Nonempty (PreparedBinaryCompactification f) := by
  obtain ⟨cK, disjK⟩ := E.neighborhoods_input b cS cU left
  obtain ⟨cL, disjL⟩ := F.neighborhoods_input a cS cV right
  have cH := D.proper_left.2.1.2.source (E.proper_y.2.1.2.source cS)
  obtain ⟨O, P, cO, cP, KO, LP, OC, PD, dcov⟩ := exists_binary_compact_open_neighborhoods
    D.p D.q cH _ _ _ _ isClosed_closure isClosed_closure cK cL disjK disjL exclude
  have o : Set.range (E.j ≫ E.i).val.hom.base ⊆ O := Set.Subset.trans Set.subset_union_left KO
  have p : Set.range (F.j ≫ F.i).val.hom.base ⊆ P := Set.Subset.trans Set.subset_union_left LP
  let A := E.neighborhoodPiece O o
  let B := F.neighborhoodPiece P p
  obtain ⟨l, l₁, l₂⟩ := D.exists_common_chart
  have la : A.inOpen ≫ A.inModel = E.j ≫ E.i := (E.factor_neighborhood O o).choose_spec.2
  have lb : B.inOpen ≫ B.inModel = F.j ≫ F.i := (F.factor_neighborhood P p).choose_spec.2
  have ra : Set.range A.inModel.val.hom.base = O.carrier := Subtype.range_coe
  have rb : Set.range B.inModel.val.hom.base = P.carrier := Subtype.range_coe
  refine ⟨{
    left := A, right := B, source_cover := cover,
    left_compact := ra ▸ cO, right_compact := rb ▸ cP,
    left_closed := E.neighborhood_closed O o OC, right_closed := F.neighborhood_closed P p PD,
    left_exclusive := E.exclusive F O P o p (Set.Subset.trans Set.subset_union_right KO),
    right_exclusive := F.exclusive E P O p o (Set.Subset.trans Set.subset_union_right LP),
    comparison := D.H, graph := D.k, graph_closed := D.closed, common := l,
    common_left := ?_, common_right := ?_, comparison_cover := ?_
  }⟩
  · exact (congrArg (pullback.fst a b ≫ ·) la).symm ▸ l₁
  · exact (congrArg (pullback.snd a b ≫ ·) lb).symm ▸ l₂
  · intro z
    rw [ra, rb]
    change D.p.val.hom.base z ∈ O ∨ D.q.val.hom.base z ∈ P
    exact dcov z

end NagataVerification.PointedMonoidScheme.BinaryGraphComparison
