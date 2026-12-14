import NagataVerification.Construction2_26
import NagataVerification.MonoidPushouts
import NagataVerification.Definition2_3
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic

set_option linter.style.header false

/-! # Proposition 3.8 — affine formulas for realization

The contracted algebra preserves pushouts, quotient maps, and finite generation.
The localization formula identifies the ordinary principal open corresponding to
a principal open of the monoid scheme.
-/

namespace NagataVerification.PointedMonoidAlgebra

open CategoryTheory Limits
universe u
variable (k : Type u) [CommRing k]
variable {A B C : Type u} [CommMonoidWithZero A] [CommMonoidWithZero B] [CommMonoidWithZero C]

/-- Algebra induction on the contracted monomials. -/
theorem induction {P : PointedMonoidAlgebra k A → Prop} (m : ∀ a, P (monomial k A a))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : k) x, P x → P (r • x)) (x : PointedMonoidAlgebra k A) : P x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using MonoidAlgebra.induction_on with
  | of a => exact m a
  | add a b ha hb => exact add _ _ ha hb
  | smul r a ha => exact smul r _ ha

/-- A surjective pointed homomorphism gives a surjective algebra homomorphism. -/
theorem map_surjective (f : A →*₀ B) (hf : Function.Surjective f) :
    Function.Surjective (map k f) := by
  intro y
  induction y using induction k with
  | m b =>
    obtain ⟨a,rfl⟩ := hf b
    exact ⟨monomial k A a, map_monomial k f a⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | smul r x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨r • a,map_smul _ _ _⟩

/-- The algebra map associated to a finitely generated pointed monoid map is of finite type. -/
theorem map_finiteType (f : A →*₀ B) (hf : MonoidFiniteType f) :
    (map k f).toRingHom.FiniteType := by
  classical
  obtain ⟨n,v,hv⟩ := hf
  let R := PointedMonoidAlgebra k A
  let T := PointedMonoidAlgebra k B
  let : Algebra R T := (map k f).toRingHom.toAlgebra
  let s := Finset.univ.image (fun i : Fin n => monomial k B (v i))
  let D := Algebra.adjoin R (s : Set T)
  refine ⟨s, top_unique fun x hxTop => ?_⟩
  clear hxTop
  change x ∈ D
  induction x using induction k with
  | m b =>
    have hb : b ∈ Submonoid.closure (Set.range f ∪ Set.range v) := hv.symm ▸ Submonoid.mem_top b
    induction hb using Submonoid.closure_induction with
    | mem b hb =>
      rcases hb with ⟨a,rfl⟩ | ⟨i,rfl⟩
      · rw [← map_monomial k f a]
        exact D.algebraMap_mem (monomial k A a)
      · exact Algebra.subset_adjoin (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
    | one => exact (map_one (monomial k B)).symm ▸ D.one_mem
    | mul _ _ _ _ h h' => rw [map_mul]; exact D.mul_mem h h'
  | add _ _ h h' => exact D.add_mem h h'
  | smul r x hx =>
    rw [Algebra.smul_def, ← (map k f).commutes]
    exact D.mul_mem (D.algebraMap_mem _) hx

/-- The balanced pushout of pointed monoids realizes to a pushout of commutative
algebras. Thus it has the relative tensor product's universal property. -/
theorem map_isPushout (f : A →*₀ B) (g : A →*₀ C) :
    IsPushout ((functor k).map (X := .of A) (Y := .of B) f)
      ((functor k).map (X := .of A) (Y := .of C) g)
      ((functor k).map (X := .of B) (Y := .of (pointedPushout f g)) (pointedPushoutInl f g))
      ((functor k).map (X := .of C) (Y := .of (pointedPushout f g)) (pointedPushoutInr f g)) := by
  let := (adjunction k).isLeftAdjoint
  exact (functor k).map_isPushout (pointedPushout_isPushout f g)

section Localization

variable (t : A)

private abbrev awayMap : A →*₀ Localization.Away t :=
  MonoidWithZeroHom.ofClass (Localization.Away.monoidOf t)

private abbrev ringLoc := Localization.Away (monomial k A t)

private noncomputable abbrev intoRingLoc : A →*₀ ringLoc k t :=
  (algebraMap (PointedMonoidAlgebra k A) (ringLoc k t)).toMonoidWithZeroHom.comp
    (monomial k A)

private theorem intoRingLoc_units (y : Submonoid.powers t) : IsUnit (intoRingLoc k t y) := by
  obtain ⟨n,hn⟩ := y.property
  rw [← hn, map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit (S := ringLoc k t) (monomial k A t)).pow n

private noncomputable def awayMonomial : Localization.Away t →*₀ ringLoc k t :=
  (Localization.Away.monoidOf t).lift₀ (intoRingLoc k t) (intoRingLoc_units k t)

private theorem awayMonomial_apply (a : A) :
    awayMonomial k t (awayMap t a) = intoRingLoc k t a :=
  Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf t)
    (g := (intoRingLoc k t).toMonoidHom) (intoRingLoc_units k t) a

private theorem awayMap_isUnit : IsUnit (map k (awayMap t) (monomial k A t)) := by
  rw [map_monomial]
  exact ((Localization.Away.monoidOf t).map_units ⟨t, Submonoid.mem_powers t⟩).map
    (monomial k (Localization.Away t))

/-- Contracting the principal localization gives the localization of the
contracted algebra at the corresponding monomial. -/
noncomputable def awayEquiv :
    PointedMonoidAlgebra k (Localization.Away t) ≃ₐ[k] Localization.Away (monomial k A t) := by
  let F := lift k (awayMonomial k t)
  let G : ringLoc k t →ₐ[k] PointedMonoidAlgebra k (Localization.Away t) :=
    IsLocalization.Away.liftAlgHom (monomial k A t) (awayMap_isUnit k t)
  have hF (a : A) : F (monomial k _ (awayMap t a)) = intoRingLoc k t a :=
    (lift_monomial k _ _).trans (awayMonomial_apply k t a)
  have hG (x : PointedMonoidAlgebra k A) :
      G ((algebraMap (PointedMonoidAlgebra k A) (ringLoc k t)) x) = map k (awayMap t) x :=
    IsLocalization.Away.lift_eq (monomial k A t) (awayMap_isUnit k t) x
  apply AlgEquiv.ofAlgHom F G
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (monomial k A t))
    apply RingHom.ext
    intro x
    change F (G ((algebraMap _ _) x)) = (algebraMap _ _) x
    rw [hG]
    let j := IsScalarTower.toAlgHom k (PointedMonoidAlgebra k A) (ringLoc k t)
    exact DFunLike.congr_fun (hom_ext k (f := F.comp (map k (awayMap t))) (g := j)
      (fun a => (congrArg F (map_monomial k _ a)).trans (hF a))) x
  · apply hom_ext
    intro z
    let M := Localization.Away.monoidOf t
    let l := (G.comp F).toRingHom.toMonoidHom.comp (monomial k (Localization.Away t)).toMonoidHom
    let r := (monomial k (Localization.Away t)).toMonoidHom
    have he : l = r := M.epic_of_localizationMap (MonoidHom.ext fun a => by
      change G (F (monomial k _ (awayMap t a))) = _
      rw [hF]
      exact (hG _).trans (map_monomial k _ a))
    exact DFunLike.congr_fun he z

/-- The coordinate isomorphism respects every original monomial. -/
theorem awayEquiv_monomial (a : A) :
    awayEquiv k t (monomial k _ (awayMap t a)) =
      algebraMap _ _ (monomial k A a) :=
  (lift_monomial k _ _).trans (awayMonomial_apply k t a)

end Localization

end NagataVerification.PointedMonoidAlgebra
