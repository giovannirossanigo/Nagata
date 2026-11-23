import NagataVerification.Proposition2_17
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

set_option linter.style.header false

/-! # Scheme properties of affine realization

The contracted-algebra colimit is also a pushout of ordinary rings: the
forgetful functor from algebras preserves connected colimits. Consequently
the balanced monoid pushout gives an actual pullback of ordinary schemes.
-/

namespace NagataVerification.PointedMonoidAlgebra

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
universe u
variable (k : Type u) [CommRing k]
variable {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero C]

/-- The homomorphism of ordinary rings obtained by realizing a pointed monoid map. -/
noncomputable abbrev ringMap (f : A →*₀ B) :=
  CommRingCat.ofHom (map k f).toRingHom

/-- A balanced pushout gives a pushout even after forgetting the base algebra. -/
theorem ringMap_isPushout (f : A →*₀ B) (g : A →*₀ C) :
    IsPushout (ringMap k f) (ringMap k g) (ringMap k (pointedPushoutInl f g))
      (ringMap k (pointedPushoutInr f g)) := by
  let F := (commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙ Under.forget (CommRingCat.of k)
  exact F.map_isPushout (map_isPushout k f g)

/-- Algebra structure determined by a pointed monoid map, used for the
relative tensor product. -/
noncomputable abbrev mapAlgebra (f : A →*₀ B) : Algebra (PointedMonoidAlgebra k A) (PointedMonoidAlgebra k B) :=
  (map k f).toRingHom.toAlgebra

/-- Coordinates of the realized fiber product. The comparison respects the
left coefficient algebra, and both inclusions are the universal pushout legs. -/
noncomputable def pushoutTensorEquiv (f : A →*₀ B) (g : A →*₀ C) :
    letI := mapAlgebra k f
    letI := mapAlgebra k g
    letI := mapAlgebra k (pointedPushoutInl f g)
    (PointedMonoidAlgebra k B ⊗[PointedMonoidAlgebra k A] PointedMonoidAlgebra k C)
      ≃ₐ[PointedMonoidAlgebra k B] PointedMonoidAlgebra k (pointedPushout f g) := by
  letI := mapAlgebra k f
  letI := mapAlgebra k g
  letI := mapAlgebra k (pointedPushoutInl f g)
  let h := CommRingCat.isPushout_tensorProduct
    (PointedMonoidAlgebra k A) (PointedMonoidAlgebra k B) (PointedMonoidAlgebra k C)
  let H := ringMap_isPushout k f g
  let e := h.isoIsPushout _ _ H
  exact { __ := e.commRingCatIsoToRingEquiv
          commutes' := fun b => congrArg (fun q => q.hom b) (h.inl_isoIsPushout_hom _ _ H) }

/-- Realization of the affine fiber product in pointed monoid schemes is
the fiber product of the ordinary affine schemes. -/
theorem specMap_isPullback (f : A →*₀ B) (g : A →*₀ C) :
    IsPullback (Spec.map (ringMap k (pointedPushoutInl f g)))
      (Spec.map (ringMap k (pointedPushoutInr f g)))
      (Spec.map (ringMap k f)) (Spec.map (ringMap k g)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (ringMap_isPushout k f g)

/-- The realized morphism associated to a quotient is a closed immersion. -/
theorem specMap_isClosedImmersion (f : A →*₀ B) (hf : Function.Surjective f) :
    AlgebraicGeometry.IsClosedImmersion (Spec.map (ringMap k f)) :=
  IsClosedImmersion.spec_of_surjective _ (map_surjective k f hf)

/-- Finitely generated monoid maps realize to morphisms which are locally of
finite type and quasi-compact, hence of finite type. -/
theorem specMap_finiteType (f : A →*₀ B) (hf : MonoidFiniteType f) :
    LocallyOfFiniteType (Spec.map (ringMap k f)) ∧ QuasiCompact (Spec.map (ringMap k f)) :=
  ⟨HasRingHomProperty.Spec_iff.mpr (map_finiteType k f hf), inferInstance⟩

/-- Every affine realization map is separated. -/
theorem specMap_isSeparated (f : A →*₀ B) : IsSeparated (Spec.map (ringMap k f)) :=
  inferInstance

end NagataVerification.PointedMonoidAlgebra
