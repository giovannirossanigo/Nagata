import NagataVerification.Proposition3_8

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme
open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {U X Y S : PointedMonoidScheme.{u}}

/-- The graph into the relative product is a closed immersion for separated target. -/
theorem IsSeparated.isClosedImmersion_graph {p : Y ⟶ S} (hp : IsSeparated p) (g : X ⟶ Y) :
    IsClosedImmersion (pullback.lift (f := g ≫ p) (g := p) (𝟙 X) g (by simp)) := by
  obtain ⟨_,h⟩ := hp
  exact h.baseChange (pullback_lift_diagonal_isPullback g p)

/-- Lemma 3.11. Every map over the base from a proper scheme to a separated scheme is proper. -/
theorem IsProper.of_comp_separated {f : X ⟶ S} (hf : IsProper f) (g : X ⟶ Y) (p : Y ⟶ S)
    (hp : IsSeparated p) (fac : g ≫ p = f) : IsProper g := by
  subst f
  have proj := hf.baseChange (IsPullback.of_hasPullback (g ≫ p) p)
  have H := (hp.isClosedImmersion_graph g).isProper.comp proj
  simpa only [pullback.lift_snd] using H


end NagataVerification.PointedMonoidScheme
