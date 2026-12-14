import NagataVerification.Corollary4_10

set_option linter.style.header false

/-! # Remark 4.19 — relative compactification by graph closure

Any quasi-compact open immersion into a scheme proper over a base gives a
compactification over each separated target over that base. This formalizes
the graph construction used for a morphism of toric monoid schemes once an
absolute compactification of its source is given.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X S B P : PointedMonoidScheme.{u}}

/-- The closure of the graph gives a relative compactification from an
absolute one. Its restriction to the original open of the compactification
is exactly the graph. -/
theorem relative_compactification_by_graph_closure (j : X ⟶ P) [SheafedSpace.IsOpenImmersion j.val]
    (qc : IsQuasiCompact j) (p : P ⟶ B) (proper : IsProper p) (s : S ⟶ B)
    (sep : IsSeparated s) (f : X ⟶ S) (over : j ≫ p = f ≫ s) :
    ∃ (Z : PointedMonoidScheme.{u}) (l : X ⟶ Z) (i : Z ⟶ pullback p s),
      IsSchematicImage (pullback.lift j f over) l i ∧ IsSchematicallyDense l ∧
      IsQuasiCompact l ∧ IsProper (i ≫ pullback.snd _ _) ∧
      l ≫ i ≫ pullback.snd _ _ = f ∧ IsPullback l (𝟙 _) (i ≫ pullback.fst _ _) j := by
  let graph := pullback.lift j f over
  let sq := IsPullback.of_hasPullback p s
  have qgraph : IsQuasiCompact graph := qc.of_comp_separated graph _
    (sep.baseChange sq.flip) (pullback.lift_fst _ _ _)
  obtain ⟨Z, l, i, img, dense⟩ := exists_schematicImage graph qgraph
  have left : l ≫ i ≫ pullback.fst _ _ = j := by
    rw [← Category.assoc, img.fac]
    exact pullback.lift_fst _ _ _
  have right : l ≫ i ≫ pullback.snd _ _ = f := by
    rw [← Category.assoc, img.fac]
    exact pullback.lift_snd _ _ _
  have openSquare := (img.closed.isProper.1.comp (sep.baseChange sq.flip)).isPullback_of_dense_section
    j l dense left
  exact ⟨Z, l, i, img, ⟨(openPullback_properties openSquare).1, dense⟩, qc.baseChange openSquare.flip,
    img.closed.isProper.comp (proper.baseChange sq), right, openSquare⟩

end NagataVerification.PointedMonoidScheme
