import NagataVerification.Construction2_35MProj

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The structural morphism on homogeneous affine charts -/

namespace NagataVerification.MonoidGrading

open CategoryTheory PointedMonoidSpectrum PointedMonoidScheme
universe u
variable {R : Type u} [CommMonoidWithZero R] (G : MonoidGrading R)
noncomputable section

/-- The ordinary localization of a degree-zero coefficient gives a
degree-zero fraction on every homogeneous chart. -/
def coefficient (s : G.Term) : G.zeroPart →*₀ Term.chart G s where
  toFun x := ⟨awayHom s.val.1 x.val, 0, x.val, by rw [Nat.zero_mul]; exact x.property, by simp⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

@[simp] theorem coefficient_val (s : G.Term) (x : G.zeroPart) :
    (G.coefficient s x).val = awayHom s.val.1 x.val := rfl

/-- Restricting a coefficient along any homogeneous chart map preserves it. -/
theorem termRestrict_coefficient {s t : G.Term} (h : s ∣ t) :
    (G.termRestrict h).comp (G.coefficient s) = G.coefficient t :=
  MonoidWithZeroHom.ext (fun z => Subtype.ext (awayDvd_apply (G.element_dvd h) z.val))

private theorem coefficient_affine_comp {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [CommMonoidWithZero C] (f : A →*₀ B) (g : B →*₀ C) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

private theorem transport (s t : G.Term) (h : s=t) :
    eqToHom (congrArg (fun v : G.Term => affine (Term.chart G v)) h) ≫
      affineMap (G.coefficient t) = affineMap (G.coefficient s) := by
  subst t
  simp

/-- Composing any standard chart with the projective structure morphism
is exactly the affine morphism induced by its degree-zero coefficients. -/
theorem standardChart_toBase (i : G.Positive) : G.standardChart i ≫ G.mProjToBase =
    affineMap (G.coefficient i.val) := by
  classical
  let D := G.standardDiagram
  have empty : G.product (Subtype.val : G.Positive → G.Term) ∅ = 1 := Finset.prod_empty
  have fac : D.chart i ≫ G.mProjToBase =
      affineMap (G.coefficient (G.product Subtype.val {i})) := by
    change D.chart i ≫ D.toBase ≫ _ = _
    rw [← Category.assoc,D.chart_toBase]
    change affineMap (G.termRestrict (G.product_dvd Subtype.val (Finset.empty_subset {i}))) ≫
      (eqToHom _ ≫ affineMap G.zeroPartMap) = _
    have tr := G.transport _ _ empty
    change eqToHom _ ≫ affineMap G.zeroPartMap = affineMap (G.coefficient _) at tr
    rw [tr,← coefficient_affine_comp,G.termRestrict_coefficient]
  change (affineMap (G.termRestrict (dvd_of_eq (G.singletonTerm i))) ≫ D.chart i) ≫ G.mProjToBase = _
  rw [Category.assoc,fac,← coefficient_affine_comp,G.termRestrict_coefficient]

end
end NagataVerification.MonoidGrading
