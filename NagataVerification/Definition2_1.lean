import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Equiv
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Ring.PUnit
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

set_option linter.style.header false

/-!
# Definition 2.1: pointed commutative monoids

The bundled category has zero-preserving multiplicative maps as morphisms.
Its initial object is the two-element monoid; its terminal object is the zero monoid.
-/

namespace NagataVerification

open CategoryTheory CategoryTheory.Limits
universe u

/-- The category of pointed commutative monoids, including the zero monoid. -/
structure PointedCommMonCat : Type (u + 1) where
  carrier : Type u
  [str : CommMonoidWithZero carrier]

attribute [instance] PointedCommMonCat.str

namespace PointedCommMonCat

instance : CoeSort PointedCommMonCat (Type u) := ⟨carrier⟩

/-- Bundle a pointed commutative monoid. -/
abbrev of (A : Type u) [CommMonoidWithZero A] : PointedCommMonCat := ⟨A⟩

instance : Category PointedCommMonCat where
  Hom A B := A →*₀ B
  id A := MonoidWithZeroHom.id A
  comp f g := g.comp f

instance : ConcreteCategory PointedCommMonCat (· →*₀ ·) where
  hom f := f
  ofHom f := f

/-- The monoid with one element. -/
abbrev zeroMonoid : PointedCommMonCat.{u} := of PUnit

/-- The monoid with two elements, zero and one. -/
abbrev fieldOne : PointedCommMonCat.{u} := of (WithZero PUnit)

instance (A : PointedCommMonCat.{u}) : Unique (A ⟶ zeroMonoid) where
  default :=
    { toFun := fun _ => PUnit.unit
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  uniq f := by apply MonoidWithZeroHom.ext; intro a; exact Subsingleton.elim _ _

/-- The zero monoid is terminal. -/
def zeroMonoidIsTerminal : IsTerminal zeroMonoid.{u} := IsTerminal.ofUnique _

instance (A : PointedCommMonCat.{u}) : Unique (fieldOne ⟶ A) where
  default := WithZero.lift' (1 : PUnit →* A)
  uniq f := by
    apply MonoidWithZeroHom.ext
    intro x
    cases x with
    | none => exact f.map_zero
    | some x =>
      have hx : x = 1 := Subsingleton.elim _ _
      subst x
      exact f.map_one

/-- The two-element pointed monoid is initial. -/
def fieldOneIsInitial : IsInitial fieldOne.{u} := IsInitial.ofUnique _

/-- A bijective pointed homomorphism is a categorical isomorphism. -/
theorem isIso_of_bijective {A B : PointedCommMonCat.{u}} (f : A ⟶ B)
    (hf : Function.Bijective f) : IsIso f := by
  let e : A ≃* B := MulEquiv.ofBijective (show A →*₀ B from f) hf
  exact ⟨⟨e.symm.toMonoidWithZeroHom,
    MonoidWithZeroHom.ext (fun a => e.symm_apply_apply a),
    MonoidWithZeroHom.ext (fun b => e.apply_symm_apply b)⟩⟩

/-- Categorical isomorphisms reflect and preserve units. -/
theorem isUnit_map_iff_of_isIso {A B : PointedCommMonCat.{u}} (f : A ⟶ B)
    [IsIso f] (a : A) : IsUnit (f a) ↔ IsUnit a :=
  MulEquiv.isUnit_map (MulEquiv.ofBijective (show A →*₀ B from f)
    (ConcreteCategory.bijective_of_isIso f)) (x := a)

end PointedCommMonCat
end NagataVerification

namespace NagataVerification.PointedCommMonCat

open CategoryTheory CategoryTheory.Limits
universe u
variable {J : Type u} [Category.{u} J] (F : J ⥤ PointedCommMonCat.{u})

/-- Compatible tuples in a diagram form a submonoid of the product. -/
def compatibleTuples : Submonoid (∀ j, F.obj j) where
  carrier := {s | ∀ ⦃i j⦄ (f : i ⟶ j), F.map f (s i) = s j}
  one_mem' := fun {_ _} f => map_one (show F.obj _ →*₀ F.obj _ from F.map f)
  mul_mem' := by
    intro a b ha hb i j f
    exact (map_mul (show F.obj i →*₀ F.obj j from F.map f) (a i) (b i)).trans
      (congrArg₂ (· * ·) (ha f) (hb f))

/-- Compatible tuples inherit zero and multiplication pointwise. -/
instance compatibleTuplesCommMonoidWithZero : CommMonoidWithZero (compatibleTuples F) where
  __ := (inferInstance : CommMonoid (compatibleTuples F))
  zero := ⟨0, fun {_ _} f => map_zero (show F.obj _ →*₀ F.obj _ from F.map f)⟩
  zero_mul := fun a => Subtype.ext (zero_mul a.val)
  mul_zero := fun a => Subtype.ext (mul_zero a.val)

/-- The explicit limit cone of a small diagram of pointed commutative monoids. -/
def compatibleTuplesCone : Cone F where
  pt := of (compatibleTuples F)
  π :=
    { app := fun j =>
        { toFun := fun s => s.val j
          map_zero' := rfl
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      naturality := by
        intro i j f
        apply MonoidWithZeroHom.ext
        intro s
        exact (s.property f).symm }

/-- The compatible-tuple cone satisfies the full universal property of the limit. -/
def compatibleTuplesConeIsLimit : IsLimit (compatibleTuplesCone F) where
  lift s :=
    { toFun := fun a => ⟨fun j => s.π.app j a,
        fun {_ _} f => (ConcreteCategory.congr_hom (s.π.naturality f) a).symm⟩
      map_zero' := Subtype.ext (funext fun j =>
        map_zero (show s.pt →*₀ F.obj j from s.π.app j))
      map_one' := Subtype.ext (funext fun j =>
        map_one (show s.pt →*₀ F.obj j from s.π.app j))
      map_mul' := fun a b => Subtype.ext (funext fun j =>
        map_mul (show s.pt →*₀ F.obj j from s.π.app j) a b) }
  fac _ _ := rfl
  uniq s m h := by
    apply MonoidWithZeroHom.ext
    intro a
    apply Subtype.ext
    funext j
    exact ConcreteCategory.congr_hom (h j) a

instance : HasLimit F := ⟨⟨compatibleTuplesCone F, compatibleTuplesConeIsLimit F⟩⟩

/-- Pointed commutative monoids have all small limits. -/
instance : HasLimits PointedCommMonCat.{u} where
  has_limits_of_shape _ _ := ⟨fun _ => inferInstance⟩

end NagataVerification.PointedCommMonCat

namespace NagataVerification.PointedCommMonCat

open CategoryTheory
universe u

/-- Forget the distinguished zero, retaining the underlying multiplicative monoid. -/
def forgetZero : PointedCommMonCat.{u} ⥤ MonCat.{u} where
  obj A := MonCat.of A
  map f := MonCat.ofHom (show _ →*₀ _ from f).toMonoidHom

end NagataVerification.PointedCommMonCat

namespace NagataVerification.PointedCommMonCat

open CategoryTheory CategoryTheory.Limits
universe u
variable {J : Type u} [Category.{u} J] (F : J ⥤ PointedCommMonCat.{u})

/-- Forgetting pointed-monoid structure preserves the explicit compatible-tuple limit. -/
def forgetCompatibleTuplesConeIsLimit :
    IsLimit ((forget PointedCommMonCat).mapCone (compatibleTuplesCone F)) where
  lift s := ↾(fun a => ⟨fun j => s.π.app j a,
    fun {_ _} f => (ConcreteCategory.congr_hom (s.π.naturality f) a).symm⟩)
  fac _ _ := rfl
  uniq s m h := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    funext j
    exact ConcreteCategory.congr_hom (h j) a

instance : PreservesLimit F (forget PointedCommMonCat.{u}) :=
  preservesLimit_of_preserves_limit_cone (compatibleTuplesConeIsLimit F)
    (forgetCompatibleTuplesConeIsLimit F)

/-- The underlying-set functor preserves all small limits. -/
instance forget_preservesLimits : PreservesLimits (forget PointedCommMonCat.{u}) where
  preservesLimitsOfShape := { preservesLimit := fun {_} => inferInstance }

/-- The underlying-set functor detects isomorphisms. -/
instance forget_reflectsIsomorphisms : (forget PointedCommMonCat.{u}).ReflectsIsomorphisms where
  reflects f _ := isIso_of_bijective f
    ((CategoryTheory.isIso_iff_bijective ((forget PointedCommMonCat).map f)).mp inferInstance)

end NagataVerification.PointedCommMonCat
