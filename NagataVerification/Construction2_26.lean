import NagataVerification.Definition2_1
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

set_option linter.style.header false

/-! # Construction 2.26 — the contracted algebra of a pointed monoid

The zero of the monoid represents the zero vector. This quotient of the
ordinary monoid algebra has the expected universal property for homomorphisms
preserving zero, including when a product of two nonzero monomials vanishes.
-/

namespace NagataVerification

open CategoryTheory
universe u
variable (k A : Type u) [CommRing k] [CommMonoidWithZero A]

/-- Kill the basis element indexed by the absorbing zero in the ordinary monoid algebra. -/
noncomputable def zeroMonomialIdeal : Ideal (MonoidAlgebra k A) := Ideal.span {MonoidAlgebra.of k A 0}

abbrev PointedMonoidAlgebra := MonoidAlgebra k A ⧸ zeroMonomialIdeal k A

namespace PointedMonoidAlgebra

variable {B C : Type u} [CommMonoidWithZero B] [CommMonoidWithZero C]

/-- The universal zero-preserving multiplicative map into the contracted algebra. -/
noncomputable def monomial : A →*₀ PointedMonoidAlgebra k A where
  __ := (Ideal.Quotient.mk (zeroMonomialIdeal k A)).toMonoidHom.comp (MonoidAlgebra.of k A)
  map_zero' := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable {A}
variable {R : Type u} [CommRing R] [Algebra k R]

/-- Evaluate finite sums of pointed monomials under a zero-preserving multiplicative map. -/
noncomputable def lift (f : A →*₀ R) : PointedMonoidAlgebra k A →ₐ[k] R := by
  let l := MonoidAlgebra.lift k R A f.toMonoidHom
  apply Ideal.Quotient.liftₐ _ l
  have h : zeroMonomialIdeal k A ≤ RingHom.ker l.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    exact (MonoidAlgebra.lift_of _ _).trans f.map_zero
  exact fun _ hx => h hx

@[simp] theorem lift_monomial (f : A →*₀ R) (a : A) :
    lift k f (monomial k A a) = f a :=
  (Ideal.Quotient.lift_mk _ _ _).trans (MonoidAlgebra.lift_of _ _)

@[ext] theorem hom_ext {f g : PointedMonoidAlgebra k A →ₐ[k] R}
    (h : ∀ a, f (monomial k A a) = g (monomial k A a)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply (MonoidAlgebra.lift k R A).symm.injective
  exact MonoidHom.ext h

/-- The affine monoid-algebra adjunction on hom-sets. -/
noncomputable def liftEquiv : (A →*₀ R) ≃ (PointedMonoidAlgebra k A →ₐ[k] R) where
  toFun := lift k
  invFun φ := φ.toRingHom.toMonoidWithZeroHom.comp (monomial k A)
  left_inv f := MonoidWithZeroHom.ext (lift_monomial k f)
  right_inv _ := hom_ext k (fun a => lift_monomial k _ a)

/-- A pointed algebra homomorphism sends each monomial to its image monomial,
including monomials that become zero. -/
noncomputable def map (f : A →*₀ B) :
    PointedMonoidAlgebra k A →ₐ[k] PointedMonoidAlgebra k B :=
  lift k ((monomial k B).comp f)

@[simp] theorem map_monomial (f : A →*₀ B) (a : A) :
    map k f (monomial k A a) = monomial k B (f a) := lift_monomial k _ _

@[simp] theorem map_id : map k (MonoidWithZeroHom.id A) = AlgHom.id k _ :=
  hom_ext k (fun a => map_monomial k _ a)

@[simp] theorem map_comp (f : A →*₀ B) (g : B →*₀ C) :
    map k (g.comp f) = (map k g).comp (map k f) := by
  apply hom_ext
  intro a
  simp

/-- The contracted monoid algebra as a functor on all pointed commutative monoids. -/
noncomputable def functor : PointedCommMonCat.{u} ⥤ CommAlgCat.{u} k where
  obj A := CommAlgCat.of k (PointedMonoidAlgebra k A)
  map f := CommAlgCat.ofHom (map k f)
  map_id _ := CommAlgCat.hom_ext (map_id k)
  map_comp f g := CommAlgCat.hom_ext (map_comp k f g)


private theorem coeff_eq_zero_of_mem {x : MonoidAlgebra k A} (hx : x ∈ zeroMonomialIdeal k A)
    {t : A} (ht : t ≠ 0) : x.coeff t = 0 := by
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp hx
  clear hx
  induction z using MonoidAlgebra.induction_on with
  | of m =>
    rw [← map_mul,mul_zero]
    change Finsupp.single (0 : A) (1 : k) t = 0
    exact Finsupp.single_eq_of_ne ht
  | add m n hm hn => simp only [add_mul,MonoidAlgebra.coeff_add,Finsupp.add_apply,hm,hn,add_zero]
  | smul r m hm => simp only [smul_mul_assoc,MonoidAlgebra.coeff_smul_apply,hm,smul_zero]

private theorem mem_of_coeff_eq_zero {x : MonoidAlgebra k A}
    (h : ∀ t : A, t ≠ 0 → x.coeff t = 0) : x ∈ zeroMonomialIdeal k A := by
  classical
  have same : x = MonoidAlgebra.single 0 (x.coeff 0) := by
    ext t
    by_cases eq : t = 0
    · subst t
      simp
    · simp [Finsupp.single_eq_of_ne eq, h t eq]
  rw [same,MonoidAlgebra.single_eq_algebraMap_mul_of]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- A contracted monoid polynomial is determined by its coefficients away from zero. -/
noncomputable def coefficients :
    PointedMonoidAlgebra k A →ₗ[k] ({a : A // a ≠ 0} →₀ k) := by
  let l : MonoidAlgebra k A →ₗ[k] ({a : A // a ≠ 0} →₀ k) :=
    Finsupp.lsubtypeDomain {a : A | a ≠ 0} ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  apply ((zeroMonomialIdeal k A).restrictScalars k).liftQ l
  intro x hx
  apply Finsupp.ext
  intro t
  exact coeff_eq_zero_of_mem k hx t.property

theorem coefficients_mk (x : MonoidAlgebra k A) (t : {a : A // a ≠ 0}) :
    coefficients k (Ideal.Quotient.mk (zeroMonomialIdeal k A) x) t = x.coeff t := rfl

theorem coefficients_bijective : Function.Bijective (coefficients (A := A) k) := by
  classical
  constructor
  · intro x y eq
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    apply mem_of_coeff_eq_zero
    intro t ht
    have e := DFunLike.congr_fun eq ⟨t,ht⟩
    change x.coeff t = y.coeff t at e
    simp [e]
  · intro x
    let e : {a : A // a ≠ 0} ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
    let z : MonoidAlgebra k A := (MonoidAlgebra.coeffLinearEquiv k).symm (x.embDomain e)
    refine ⟨Ideal.Quotient.mk _ z,Finsupp.ext fun t => ?_⟩
    rw [coefficients_mk]
    exact Finsupp.embDomain_apply_self e x t

/-- The nonzero elements of the monoid index the free module basis, even for
monoids with zero divisors or a trivial unit. -/
noncomputable def basis : Module.Basis {a : A // a ≠ 0} k (PointedMonoidAlgebra k A) where
  repr := LinearEquiv.ofBijective (coefficients k) (coefficients_bijective k)


/-- The multiplicative pointed monoid of a commutative algebra. -/
def multiplicativeFunctor : CommAlgCat.{u} k ⥤ PointedCommMonCat.{u} where
  obj R := PointedCommMonCat.of R
  map f := f.hom.toRingHom.toMonoidWithZeroHom

/-- The contracted monoid algebra is left adjoint to the multiplicative
pointed-monoid functor on commutative algebras. -/
noncomputable def adjunction : functor k ⊣ multiplicativeFunctor k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A R =>
        { toFun := fun φ => φ.hom.toRingHom.toMonoidWithZeroHom.comp (monomial k A)
          invFun := fun f => CommAlgCat.ofHom (lift (R := R) k f)
          left_inv := fun _ => CommAlgCat.hom_ext (hom_ext k (fun a => lift_monomial k _ a))
          right_inv := fun f => MonoidWithZeroHom.ext (lift_monomial (R := R) k f) }
      homEquiv_naturality_left_symm := by
        intro X' X R f g
        apply CommAlgCat.hom_ext
        apply hom_ext
        intro x
        change lift (R := R) k (g.comp f) (monomial k X' x) =
          lift (R := R) k g (map k f (monomial k X' x))
        rw [map_monomial]
        exact (lift_monomial (R := R) k (g.comp f) x).trans
          (lift_monomial (R := R) k g (f x)).symm
      homEquiv_naturality_right := by
        intro X Y Y' f g
        ext x
        rfl }

end PointedMonoidAlgebra
end NagataVerification
