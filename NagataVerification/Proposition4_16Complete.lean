import NagataVerification.Proposition4_16Refinement
import NagataVerification.Proposition4_16Neighborhoods
import NagataVerification.Proposition4_16Finish

set_option linter.style.header false

/-! # Proposition 4.16 — binary compactification over a qcqs base -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory AlgebraicGeometry
universe u

/-- Two quasi-compact open charts with compactifications over the base
give a compactification of the separated finite-type scheme they cover. -/
theorem binaryCompactification (S : PointedMonoidScheme.{u})
    (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S) : BinaryCompactification S := by
  intro X U V f sep ft a b ha hb cu cv cover hu hv
  have : SheafedSpace.IsOpenImmersion a.val := ha
  have : SheafedSpace.IsOpenImmersion b.val := hb
  obtain ⟨E, left⟩ := BinaryGraphExtension.exists_separated_boundary
    f a b sep ft c qs cu cv cover hu
  obtain ⟨F, right⟩ := BinaryGraphExtension.exists_separated_boundary
    f b a sep ft c qs cv cu (fun x => (cover x).symm) hv
  obtain ⟨E', D, left', exclude⟩ := BinaryGraphComparison.exists_disjoint_comparison
    E F (ft.2.source c) c qs cover left right
  obtain ⟨prepared⟩ := D.exists_prepared_compactification c cu cv cover left' right exclude
  obtain ⟨Y, i, p, hi, _, hp, fac⟩ := prepared.hasCompactification sep ft c qs
  exact ⟨Y, i, p, hi, hp, fac⟩

end NagataVerification.PointedMonoidScheme
