import NagataVerification.Notation2_9
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators

set_option linter.style.header false

/-!
# Definition 2.2 — polynomial pointed monoids

Monomials over the initial pointed monoid are finite multisets of variables,
with a separate absorbing zero. Extension of coefficients gives the polynomial
monoid over any pointed coefficient monoid.
-/

namespace NagataVerification

open CategoryTheory Limits
universe u
variable {ι A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero C]

/-- The free pointed commutative monoid on a type of variables. -/
abbrev FreePointedMonoid (ι : Type u) := WithZero (Multiplicative (Multiset ι))

namespace FreePointedMonoid

/-- The degree-one monomial given by one variable. -/
def var (i : ι) : FreePointedMonoid ι := (Multiplicative.ofAdd ({i} : Multiset ι) : Multiplicative (Multiset ι))

/-- Evaluate a monomial by multiplying the specified values of its variables. -/
def eval (v : ι → A) : FreePointedMonoid ι →*₀ A := WithZero.lift' {
    toFun := fun m => (m.toAdd.map v).prod
    map_one' := Multiset.prod_zero
    map_mul' := fun x y => by
      change ((x.toAdd + y.toAdd).map v).prod = _
      rw [Multiset.map_add,Multiset.prod_add] }

@[simp] theorem eval_var (v : ι → A) (i : ι) : eval v (var i) = v i := by
  change (({i} : Multiset ι).map v).prod = v i
  simp

theorem hom_ext {p q : FreePointedMonoid ι →*₀ A} (eq : ∀ i, p (var i) = q (var i)) : p = q := by
  ext z
  exact eq z

theorem var_regular (i : ι) : IsLeftRegular (var i) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact (WithZero.coe_ne_zero (show (↑((Multiplicative.ofAdd ({i} : Multiset ι)) * b) :
        FreePointedMonoid ι) = 0 from h.symm)).elim
  | some a =>
    cases y with
    | none => exact (WithZero.coe_ne_zero (show (↑((Multiplicative.ofAdd ({i} : Multiset ι)) * a) :
        FreePointedMonoid ι) = 0 from h)).elim
    | some b =>
      have e : ({i} : Multiset ι) + a.toAdd = {i} + b.toAdd := WithZero.coe_injective h
      exact congrArg (fun m : Multiset ι => (↑(Multiplicative.ofAdd m) : FreePointedMonoid ι))
        (add_left_cancel e)

end FreePointedMonoid

private abbrev scalarFromFieldOne (A : Type u) [CommMonoidWithZero A] :
    PointedCommMonCat.fieldOne.{u} →*₀ A := PointedCommMonCat.fieldOneIsInitial.to (.of A)

/-- Extension of coefficients of the free pointed monoid. -/
abbrev PolynomialPointedMonoid (A ι : Type u) [CommMonoidWithZero A] :=
  pointedPushout (scalarFromFieldOne A) (scalarFromFieldOne (FreePointedMonoid ι))

namespace PolynomialPointedMonoid

def coefficient (A ι : Type u) [CommMonoidWithZero A] : A →*₀ PolynomialPointedMonoid A ι :=
  pointedPushoutInl _ _

def var (A : Type u) [CommMonoidWithZero A] (i : ι) : PolynomialPointedMonoid A ι :=
  pointedPushoutInr (scalarFromFieldOne A) _ (FreePointedMonoid.var i)

private theorem balance (f : A →*₀ B) (v : ι → B) :
    f.comp (scalarFromFieldOne A) = (FreePointedMonoid.eval v).comp (scalarFromFieldOne (FreePointedMonoid ι)) :=
  PointedCommMonCat.fieldOneIsInitial.hom_ext (Y := PointedCommMonCat.of B) _ _

def eval (f : A →*₀ B) (v : ι → B) : PolynomialPointedMonoid A ι →*₀ B :=
  pointedPushoutDesc _ _ f (FreePointedMonoid.eval v) (balance f v)

@[simp] theorem eval_coefficient (f : A →*₀ B) (v : ι → B) (a : A) :
    eval f v (coefficient A ι a) = f a :=
  DFunLike.congr_fun (pointedPushoutDesc_inl (scalarFromFieldOne A) (scalarFromFieldOne (FreePointedMonoid ι)) f (FreePointedMonoid.eval v) (balance f v)) a

@[simp] theorem eval_var (f : A →*₀ B) (v : ι → B) (i : ι) : eval f v (var A i) = v i :=
  (DFunLike.congr_fun (pointedPushoutDesc_inr (scalarFromFieldOne A) (scalarFromFieldOne (FreePointedMonoid ι)) f (FreePointedMonoid.eval v) (balance f v)) (FreePointedMonoid.var i)).trans
    (FreePointedMonoid.eval_var v i)

theorem hom_ext {p q : PolynomialPointedMonoid A ι →*₀ B}
    (hc : p.comp (coefficient A ι) = q.comp (coefficient A ι))
    (hv : ∀ i, p (var A i) = q (var A i)) : p = q := by
  apply pointedPushout_hom_ext _ _ p q hc
  exact FreePointedMonoid.hom_ext hv

/-- Evaluation on the variables gives the hom-set of the polynomial algebra
in the undercategory of the coefficient monoid. -/
noncomputable def underHomEquiv (f : A →*₀ B) :
    ((Under.mk (X := PointedCommMonCat.of A) (Y := PointedCommMonCat.of (PolynomialPointedMonoid A ι))
        (coefficient A ι)) ⟶ (Under.mk (X := PointedCommMonCat.of A) (Y := PointedCommMonCat.of B) f)) ≃ (ι → B) where
  toFun p := fun i => p.right (var A i)
  invFun v := Under.homMk (eval f v) (by apply MonoidWithZeroHom.ext; exact eval_coefficient f v)
  left_inv p := by
    apply Under.UnderMorphism.ext
    apply hom_ext
    · apply MonoidWithZeroHom.ext
      intro a
      exact (eval_coefficient _ _ a).trans (DFunLike.congr_fun (show (p.right : PolynomialPointedMonoid A ι →*₀ B).comp (coefficient A ι) = f from p.w) a).symm
    · exact eval_var _ _
  right_inv v := funext (eval_var f v)

/-- Naturality of the polynomial evaluation bijection in the target algebra. -/
theorem underHomEquiv_natural {f : A →*₀ B} {g : A →*₀ C}
    (p : (Under.mk (X := PointedCommMonCat.of A) (Y := PointedCommMonCat.of (PolynomialPointedMonoid A ι))
      (coefficient A ι)) ⟶ (Under.mk (X := PointedCommMonCat.of A) (Y := PointedCommMonCat.of B) f))
    (q : (Under.mk (X := PointedCommMonCat.of A) (Y := PointedCommMonCat.of B) f) ⟶
      (Under.mk (X := PointedCommMonCat.of A) (Y := PointedCommMonCat.of C) g)) :
    underHomEquiv g (p ≫ q) = q.right ∘ underHomEquiv f p := rfl

theorem eval_monomial (f : A →*₀ B) (v : ι → B) (x : FreePointedMonoid ι) :
    eval f v (pointedPushoutInr (scalarFromFieldOne A) _ x) = FreePointedMonoid.eval v x :=
  DFunLike.congr_fun (pointedPushoutDesc_inr _ _ f (FreePointedMonoid.eval v) (balance f v)) x

/-- The image of evaluation consists of coefficients and products of the values of the variables. -/
theorem range_eval (f : A →*₀ B) (v : ι → B) :
    MonoidHom.mrange (eval f v).toMonoidHom = Submonoid.closure (Set.range f ∪ Set.range v) := by
  let M := Submonoid.closure (Set.range f ∪ Set.range v)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,m,rfl⟩ := pointedPushout_exists_pair _ _ x
    change eval f v (coefficient A ι a * pointedPushoutInr (scalarFromFieldOne A) (scalarFromFieldOne (FreePointedMonoid ι)) m) ∈ M
    rw [map_mul,eval_coefficient,eval_monomial]
    apply M.mul_mem (Submonoid.subset_closure (Or.inl ⟨a,rfl⟩))
    cases m with
    | none => exact (map_zero (FreePointedMonoid.eval v)).symm ▸ Submonoid.subset_closure (Or.inl ⟨0,map_zero f⟩)
    | some m =>
      change (m.toAdd.map v).prod ∈ M
      apply M.multiset_prod_mem
      intro b hb
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
      exact Submonoid.subset_closure (Or.inr ⟨i,rfl⟩)
  · apply Submonoid.closure_le.mpr
    rintro _ (⟨a,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨coefficient A ι a,eval_coefficient f v a⟩
    · exact ⟨var A i,eval_var f v i⟩

end PolynomialPointedMonoid
end NagataVerification



