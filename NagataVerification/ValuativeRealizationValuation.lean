import NagataVerification.Definition3_12
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.Valuation.ValuationSubring

set_option linter.style.header false

/-! # The ordered value group of a valuation monoid

Quotienting by all valuation units retains the valuation inequalities even
when the original fraction group has torsion.
-/

namespace NagataVerification.IsValuationIn

universe u
variable {R K : Type u} [CommMonoidWithZero R] [CommGroupWithZero K] (e : R →*₀ K)

private def positive : Submonoid Kˣ where
  carrier := {a | (a : K) ∈ Set.range e}
  one_mem' := ⟨1, e.map_one⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x*y, (e.map_mul _ _).trans (congrArg₂ (·*·) hx hy)⟩

private def valuationUnits : Subgroup Kˣ where
  carrier := {a | a ∈ positive e ∧ a⁻¹ ∈ positive e}
  one_mem' := ⟨(positive e).one_mem, by simpa using (positive e).one_mem⟩
  mul_mem' := fun ha hb => ⟨(positive e).mul_mem ha.1 hb.1, by
    simpa only [mul_inv_rev] using (positive e).mul_mem hb.2 ha.2⟩
  inv_mem' := fun h => ⟨h.2, by simpa using h.1⟩

private abbrev quotientPositive := (positive e).map (QuotientGroup.mk' (valuationUnits e))

private theorem mem_quotientPositive (a : Kˣ) :
    (QuotientGroup.mk' (valuationUnits e) a) ∈ quotientPositive e ↔ a ∈ positive e := by
  constructor
  · rintro ⟨b, hb, eq⟩
    have div : a / b ∈ valuationUnits e := QuotientGroup.eq_iff_div_mem.mp eq.symm
    simpa only [div_mul_cancel] using (positive e).mul_mem div.1 hb
  · exact fun h => ⟨a, h, rfl⟩

private def valueCone : GroupCone (Kˣ ⧸ valuationUnits e) where
  __ := quotientPositive e
  eq_one_of_mem_of_inv_mem' := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ a =>
      intro ha hi
      apply (QuotientGroup.eq_one_iff a).mpr
      exact ⟨(mem_quotientPositive e a).mp ha, (mem_quotientPositive e a⁻¹).mp hi⟩

/-- An ordered group whose nonnegative classes are precisely the images
of the nonzero elements of the original valuation monoid. -/
structure OrderedValue where
  Γ : Type u
  [group : CommGroup Γ]
  [order : LinearOrder Γ]
  [ordered : IsOrderedMonoid Γ]
  value : Kˣ →* Γ
  nonnegative : ∀ a : Kˣ, 1 ≤ value a ↔ (a : K) ∈ Set.range e

attribute [instance] OrderedValue.group OrderedValue.order OrderedValue.ordered

noncomputable def orderedValue (h : IsValuationIn e) : OrderedValue e := by
  classical
  let G := Kˣ ⧸ valuationUnits e
  let C := valueCone e
  letI : HasMemOrInvMem C := ⟨fun a => by
    induction a using QuotientGroup.induction_on with
    | _ a =>
      rcases h.total a a.ne_zero with mem | mem
      · exact Or.inl ((mem_quotientPositive e a).mpr mem)
      · apply Or.inr
        apply (mem_quotientPositive e a⁻¹).mpr
        change (↑(a⁻¹) : K) ∈ Set.range e
        rwa [Units.val_inv_eq_inv_val]⟩
  letI : LinearOrder G := LinearOrder.mkOfGroupCone C
  letI : IsOrderedMonoid G := IsOrderedMonoid.mkOfCone C
  refine ⟨G,QuotientGroup.mk' _,?_⟩
  intro a
  change QuotientGroup.mk' (valuationUnits e) a / 1 ∈ C ↔ _
  rw [div_one]
  exact mem_quotientPositive e a


section Hahn

open HahnSeries
variable (k : Type u) [Field k]

/-- A classical valuation ring over the prescribed coefficients detects exactly
which fraction-group elements belong to the pointed valuation monoid. -/
structure FieldRealization where
  F : Type u
  [field : Field F]
  [algebra : Algebra k F]
  O : ValuationSubring F
  scalars : ∀ c : k, algebraMap k F c ∈ O
  φ : K →*₀ F
  integral : ∀ a : K, φ a ∈ O ↔ a ∈ Set.range e

attribute [instance] FieldRealization.field FieldRealization.algebra

private noncomputable def seriesRing (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : ValuationSubring (HahnSeries Γ k) where
  carrier := {x | 0 ≤ x.orderTop}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change 0 ≤ (x*y).orderTop
    rw [orderTop_mul]
    exact add_nonneg hx hy
  add_mem' := by
    intro x y hx hy
    apply le_trans _ (min_orderTop_le_orderTop_add (x := x) (y := y))
    exact le_min hx hy
  neg_mem' := by intro x hx; simpa only [Set.mem_ofPred_eq, orderTop_neg] using hx
  mem_or_inv_mem' := by
    intro x
    by_cases hx : 0 ≤ x.orderTop
    · exact Or.inl hx
    · right
      have ne : x ≠ 0 := by rintro rfl; simp at hx
      have h := order_mul ne (inv_ne_zero ne)
      rw [mul_inv_cancel₀ ne, order_one] at h
      change 0 ≤ (x⁻¹).orderTop
      rw [← order_eq_orderTop_of_ne_zero (inv_ne_zero ne), ← order_eq_orderTop_of_ne_zero ne] at *
      have negx : x.order ≤ 0 := le_of_not_ge (fun w =>
        hx (WithTop.coe_le_coe.mpr w))
      have eq : -x.order = (x⁻¹).order := neg_eq_of_add_eq_zero_right h.symm
      exact WithTop.coe_le_coe.mpr (eq ▸ neg_nonneg.mpr negx)

private noncomputable def seriesCharacter (V : OrderedValue e) :
    K →*₀ HahnSeries (Additive V.Γ) k := by
  classical
  let v : Kˣ →* HahnSeries (Additive V.Γ) k :=
    { toFun := fun a => HahnSeries.single (Additive.ofMul (V.value a)) 1
      map_one' := by rw [V.value.map_one]; exact HahnSeries.single_zero_one
      map_mul' := by intro a b; rw [HahnSeries.single_mul_single,one_mul,map_mul]; rfl }
  exact (WithZero.lift' v).comp WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom

/-- Torsion in the units of a valuation monoid is allowed. Its ordered
value-group monomials in a Hahn field detect all valuation inequalities. -/
noncomputable def fieldRealization (h : IsValuationIn e) : FieldRealization e k := by
  classical
  let V := orderedValue e h
  let Γ := Additive V.Γ
  let F := HahnSeries Γ k
  let O := seriesRing k Γ
  refine ⟨F,O,?_,seriesCharacter e k V,?_⟩
  · intro c
    change 0 ≤ (algebraMap k F c).orderTop
    exact orderTop_single_le
  · intro a
    by_cases eq : a = 0
    · subst a
      exact iff_of_true (by rw [map_zero]; exact O.zero_mem) ⟨0,e.map_zero⟩
    let u := Units.mk0 a eq
    have value : seriesCharacter e k V (u : K) = HahnSeries.single (Additive.ofMul (V.value u)) 1 := by
      simp only [seriesCharacter, MonoidWithZeroHom.comp_apply, MulEquiv.coe_toMonoidWithZeroHom,
        WithZero.withZeroUnitsEquiv_symm_apply_coe, WithZero.lift'_coe]
      rfl
    change seriesCharacter e k V (u : K) ∈ O ↔ (u : K) ∈ Set.range e
    rw [value]
    change 0 ≤ (HahnSeries.single (Additive.ofMul (V.value u)) (1 : k)).orderTop ↔ _
    rw [orderTop_single one_ne_zero]
    exact WithTop.coe_le_coe.trans (V.nonnegative u)

end Hahn
end NagataVerification.IsValuationIn
