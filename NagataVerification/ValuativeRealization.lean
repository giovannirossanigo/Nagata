import NagataVerification.ValuativeRealizationTests
import NagataVerification.RealizationPoints

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # the comparison with valuation rings — comparison of valuative lifting over a field -/

namespace NagataVerification.Realization

open CategoryTheory AlgebraicGeometry PointedMonoidScheme
universe u
variable (k : Type u) [Field k]
variable {X Y : PointedMonoidScheme.{u}}

private abbrev scalarAlgebra {F : Type u} [Field F] [Algebra k F]
    (O : ValuationSubring F) (sc : ∀ c : k, algebraMap k F c ∈ O) : Algebra k O :=
  ((algebraMap k F).codRestrict O.toSubring sc).toAlgebra

private def inclusion {F : Type u} [Field F] [Algebra k F]
    (O : ValuationSubring F) (sc : ∀ c : k, algebraMap k F c ∈ O) :
    letI := scalarAlgebra k O sc
    O →ₐ[k] F :=
  letI := scalarAlgebra k O sc
  { O.subtype with commutes' := fun _ => rfl }

/-- Postcomposition of an ordinary scheme point over the coefficient field. -/
noncomputable def post {A : Type u} [CommRing A] [Algebra k A]
    (l : RingPoint k A X) (f : X ⟶ Y) : RingPoint k A Y :=
  ⟨l.val ≫ realizeMap k f, by rw [Category.assoc,realizeMap_over,l.property]⟩

/-- Restriction to the generic point of the valuation ring. -/
noncomputable def generic {F : Type u} [Field F] [Algebra k F]
    (O : ValuationSubring F) (sc : ∀ c : k, algebraMap k F c ∈ O) :
    letI := scalarAlgebra k O sc
    RingPoint k O X → RingPoint k F X := by
  letI := scalarAlgebra k O sc
  intro l
  refine ⟨Spec.map (CommRingCat.ofHom O.subtype) ≫ l.val,?_⟩
  rw [Category.assoc,l.property]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

private theorem post_point {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    (p : affine A ⟶ X) (f : X ⟶ Y) :
    post k (localPoint k A p) f = localPoint k A (p ≫ f) :=
  Subtype.ext (localPoint_naturality k A p f).symm

private theorem generic_point {F : Type u} [Field F] [Algebra k F]
    (O : ValuationSubring F) (sc : ∀ c : k, algebraMap k F c ∈ O) (p : affine O ⟶ X) :
    letI := scalarAlgebra k O sc
    generic k O sc (localPoint k O p) =
      localPoint k F (affineMap O.subtype.toMonoidWithZeroHom ≫ p) := by
  letI := scalarAlgebra k O sc
  exact Subtype.ext (localPoint_naturality_ring k O F (inclusion k O sc) p).symm

/-- An arbitrary valuation ring presented with its fraction field identifies
over that field with one of the subrings used in the ordinary tests. -/
theorem valuationSubring_presentation (A F : Type u) [CommRing A] [IsDomain A]
    [ValuationRing A] [Field F] [Algebra k A] [Algebra A F] [Algebra k F]
    [IsScalarTower k A F] [IsFractionRing A F] :
    ∃ O : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ O) ∧
      ∃ h : A ≃+* O, ∀ a : A, (h a : F) = algebraMap A F a := by
  refine ⟨(ValuationRing.valuation A F).valuationSubring, ?_, ValuationRing.equivInteger A F,
    fun _ => rfl⟩
  intro c
  apply (ValuationRing.mem_integer_iff A F _).mpr
  exact ⟨algebraMap k A c, (IsScalarTower.algebraMap_apply k A F c).symm⟩

/-- Every ordinary valuative diagram over k has a lift. -/
def OrdinaryValuativeExistence (f : X ⟶ Y) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra k F] (O : ValuationSubring F)
    (sc : ∀ c : k, algebraMap k F c ∈ O),
    letI := scalarAlgebra k O sc
    ∀ (b : RingPoint k O Y) (a : RingPoint k F X),
      post k a f = generic k O sc b →
      ∃ l : RingPoint k O X, post k l f = b ∧ generic k O sc l = a

/-- Every ordinary valuative diagram over k has at most one lift. -/
def OrdinaryValuativeUniqueness (f : X ⟶ Y) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra k F] (O : ValuationSubring F)
    (sc : ∀ c : k, algebraMap k F c ∈ O),
    letI := scalarAlgebra k O sc
    ∀ l m : RingPoint k O X, post k l f = post k m f →
      generic k O sc l = generic k O sc m → l = m

theorem valuativeExistence_iff_ordinary (f : X ⟶ Y) :
    HasValuativeExistence f ↔ OrdinaryValuativeExistence k f := by
  rw [valuativeExistence_iff_multiplicativeRing k f]
  constructor
  · intro h F _ _ O sc
    letI := scalarAlgebra k O sc
    intro b a w
    obtain ⟨b',eb⟩ := (localPointEquiv k O Y).surjective b
    obtain ⟨a',ea⟩ := (localPointEquiv k F X).surjective a
    change localPoint k O b' = b at eb
    change localPoint k F a' = a at ea
    subst b a
    rw [post_point, generic_point] at w
    obtain ⟨l,ls,lg⟩ := h F O sc b' a' ((localPoint_bijective k F).1 w)
    exact ⟨localPoint k O l, (post_point k _ _).trans (congrArg _ ls),
      (generic_point k O sc l).trans (congrArg _ lg)⟩
  · intro h F _ _ O sc b a w
    letI := scalarAlgebra k O sc
    have eq : post k (localPoint k F a) f = generic k O sc (localPoint k O b) := by
      rw [post_point,generic_point,w]
    obtain ⟨l,ls,lg⟩ := h F O sc _ _ eq
    obtain ⟨l',el⟩ := (localPointEquiv k O X).surjective l
    change localPoint k O l' = l at el
    subst l
    rw [post_point] at ls
    rw [generic_point] at lg
    exact ⟨l',(localPoint_bijective k O).1 ls,(localPoint_bijective k F).1 lg⟩

theorem valuativeUniqueness_iff_ordinary (f : X ⟶ Y) :
    HasValuativeUniqueness f ↔ OrdinaryValuativeUniqueness k f := by
  rw [valuativeUniqueness_iff_multiplicativeRing k f]
  constructor
  · intro h F _ _ O sc
    letI := scalarAlgebra k O sc
    intro l m b a
    obtain ⟨l',el⟩ := (localPointEquiv k O X).surjective l
    obtain ⟨m',em⟩ := (localPointEquiv k O X).surjective m
    change localPoint k O l' = l at el
    change localPoint k O m' = m at em
    subst l m
    rw [post_point,post_point] at b
    rw [generic_point,generic_point] at a
    exact congrArg _ (h F O sc _ _ ((localPoint_bijective k O).1 b) ((localPoint_bijective k F).1 a))
  · intro h F _ _ O sc l m b a
    letI := scalarAlgebra k O sc
    apply (localPoint_bijective k O).1
    apply h F O sc
    · rw [post_point,post_point,b]
    · rw [generic_point,generic_point,a]

/-- Unique lifts for all pointed valuation monoids are equivalent to unique
lifts for all ordinary valuation rings over the chosen field. -/
theorem unique_valuative_lifting_iff_ordinary (f : X ⟶ Y) :
    HasValuativeExistence f ∧ HasValuativeUniqueness f ↔
      OrdinaryValuativeExistence k f ∧ OrdinaryValuativeUniqueness k f :=
  and_congr (valuativeExistence_iff_ordinary k f) (valuativeUniqueness_iff_ordinary k f)

end NagataVerification.Realization
