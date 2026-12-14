import NagataVerification.Proposition4_16

set_option linter.style.header false

/-! # Closed graphs of proper extensions in Corollary 4.10 -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X Y S : PointedMonoidScheme.{u}}

/-- The closed strict transform of a graph closure remains closed in the
product of the modified model and the original scheme. -/
theorem closed_graph_of_strict_transform
    {Z Y' V U : PointedMonoidScheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : Y' ⟶ Y) (z : Z ⟶ pullback f g) (hz : IsClosedImmersion z)
    (v : V ⟶ pullback (z ≫ pullback.snd f g) p) (o : U ⟶ Y) (j : U ⟶ V)
    (h : IsStrictTransform (IsPullback.of_hasPullback (z ≫ pullback.snd f g) p) o j v) :
    ∃ k : V ⟶ pullback f (p ≫ g), IsClosedImmersion k ∧
      k ≫ pullback.fst _ _ = v ≫ pullback.fst _ _ ≫ z ≫ pullback.fst _ _ ∧
      k ≫ pullback.snd _ _ = v ≫ pullback.snd _ _ := by
  obtain ⟨i, closed, right, left⟩ := closed_after_change_left p
    (IsPullback.of_hasPullback f g).flip (IsPullback.of_hasPullback f (p ≫ g)).flip
    z hz rfl (IsPullback.of_hasPullback (z ≫ pullback.snd f g) p)
  exact ⟨v ≫ i, h.image.closed.comp closed, by rw [Category.assoc, left],
    by rw [Category.assoc, right]⟩

/-- Changing the model by a morphism that preserves the extension open
preserves its closed graph. The argument also applies when the graph is
restricted to an open of the model. -/
theorem closed_graph_change_of_model
    {Y' V V' : PointedMonoidScheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (p : Y' ⟶ Y)
    (v : V ⟶ pullback f g) (hv : IsClosedImmersion v) (i : V ⟶ Y)
    (vi : v ≫ pullback.snd f g = i) (l : V' ⟶ V) (r : V' ⟶ Y')
    (sq : IsPullback l r i p) :
    ∃ k : V' ⟶ pullback f (p ≫ g), IsClosedImmersion k ∧
      k ≫ pullback.fst _ _ = l ≫ v ≫ pullback.fst _ _ ∧ k ≫ pullback.snd _ _ = r := by
  obtain ⟨k, closed, right, left⟩ := closed_after_change_left p
    (IsPullback.of_hasPullback f g).flip (IsPullback.of_hasPullback f (p ≫ g)).flip
    v hv vi sq
  exact ⟨k, closed, left, right⟩

end NagataVerification.PointedMonoidScheme
