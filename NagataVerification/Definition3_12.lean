import NagataVerification.Construction3_2
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero
import Mathlib.Order.Zorn
import Mathlib.Algebra.Group.Submonoid.Membership

set_option linter.style.header false

/-!
# Definition 3.12 — valuation monoids

A valuation inclusion exhibits the ambient pointed group as the localization
at all nonzero elements. The domination theorem realizes any specialization
of a field-valued kernel as a congruence of a valuation monoid.
-/

namespace NagataVerification

variable {R K : Type*} [CommMonoidWithZero R] [CommGroupWithZero K]

/-- An inclusion of a valuation monoid into its pointed fraction group. -/
structure IsValuationIn (e : R →*₀ K) : Prop where
  injective : Function.Injective e
  total : ∀ a : K, a ≠ 0 → a ∈ Set.range e ∨ a⁻¹ ∈ Set.range e

theorem IsValuationIn.nontrivial {e : R →*₀ K} (_h : IsValuationIn e) : Nontrivial R :=
  ⟨0, 1, fun eq => zero_ne_one (α := K)
    ((map_zero e).symm.trans ((congrArg e eq).trans (map_one e)))⟩

theorem IsValuationIn.cancellative {e : R →*₀ K} (h : IsValuationIn e) : IsCancelMulZero R := by
  apply cancellation_iff_isCancelMulZero.mp
  intro t ht a b eq
  apply h.injective
  have et : e t ≠ 0 := fun H => ht (h.injective (H.trans (map_zero e).symm))
  exact mul_left_cancel₀ et ((map_mul e t a).symm.trans ((congrArg e eq).trans (map_mul e t b)))

/-- The given ambient group is the localization at all nonzero elements. -/
def IsValuationIn.localization {e : R →*₀ K} (h : IsValuationIn e) :
    (nonZeroDivisors R).LocalizationMap K := by
  have := h.nontrivial
  have := h.cancellative
  refine ⟨e.toMonoidHom, ?_, ?_, ?_⟩
  · intro s
    apply isUnit_iff_ne_zero.mpr
    exact fun H => (nonZeroDivisors.ne_zero s.property)
      (h.injective (H.trans (map_zero e).symm))
  · intro z
    by_cases hz : z = 0
    · subst z
      exact ⟨(0, 1), by simp⟩
    rcases h.total z hz with ⟨a, rfl⟩ | ⟨a, ha⟩
    · exact ⟨(a, 1), by simp⟩
    · have na : a ≠ 0 := fun eq => (inv_ne_zero hz) (ha.symm.trans (eq ▸ map_zero e))
      refine ⟨(1, ⟨a, mem_nonZeroDivisors_of_ne_zero na⟩), ?_⟩
      change z * e a = e 1
      rw [ha, mul_inv_cancel₀ hz, map_one]
  · intro a b eq
    exact ⟨1, congrArg (1 * ·) (h.injective eq)⟩

section Domination

variable {K : Type*} [CommGroupWithZero K]

/-- A multiplicatively closed forbidden set disjoint from a submonoid can
still be avoided in a submonoid containing each nonzero element or its
inverse. The given submonoid can already contain zero. -/
theorem exists_total_submonoid_disjoint (M : Submonoid K) (B : Set K)
    (sep : ∀ z ∈ M, z ∉ B) (mul : ∀ x ∈ B, ∀ y ∈ B, x * y ∈ B) :
    ∃ V : Submonoid K, M ≤ V ∧ (∀ z ∈ V, z ∉ B) ∧ ∀ z : K, z ≠ 0 → z ∈ V ∨ z⁻¹ ∈ V := by
  classical
  let admissible : Set (Submonoid K) := {N | ∀ z ∈ N, z ∉ B}
  obtain ⟨V, hM, hV⟩ := zorn_le_nonempty₀ admissible (fun c hs hc y hy => by
    refine ⟨sSup c, ?_, fun n hn => le_sSup hn⟩
    intro z hz
    obtain ⟨N, hN, hzN⟩ := (Submonoid.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).mp hz
    exact hs hN z hzN) M sep
  have bad (z : K) (hz : z ∉ V) : ∃ a ∈ V, ∃ n : ℕ, a * z ^ (n + 1) ∈ B := by
    let W := V ⊔ Submonoid.powers z
    have notad : W ∉ admissible := by
      intro ok
      have wv := hV.2 ok (show V ≤ W from le_sup_left)
      exact hz (wv (Submonoid.mem_sup_right (Submonoid.mem_powers z)))
    change ¬∀ x ∈ W, x ∉ B at notad
    push Not at notad
    obtain ⟨x, hx, hB⟩ := notad
    obtain ⟨a, ha, _, ⟨n,rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hx
    cases n with
    | zero => exact (hV.1 _ ha (by simpa using hB)).elim
    | succ n => exact ⟨a, ha, n, hB⟩
  have powers (x : K) (hx : x ∈ B) (n : ℕ) : x ^ (n+1) ∈ B := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa only [pow_succ] using mul _ ih _ hx
  refine ⟨V, hM, hV.1, fun z hn => ?_⟩
  by_contra! h
  obtain ⟨a, ha, n, ea⟩ := bad z h.1
  obtain ⟨b, hb, m, eb⟩ := bad z⁻¹ h.2
  have e := mul _ (powers _ ea m) _ (powers _ eb n)
  have cancel : (z ^ (n+1)) ^ (m+1) * (z⁻¹ ^ (m+1)) ^ (n+1) = 1 := by
    rw [← pow_mul, ← pow_mul, inv_pow, Nat.mul_comm (m+1) (n+1)]
    exact mul_inv_cancel₀ (pow_ne_zero _ hn)
  rw [mul_pow, mul_pow, mul_mul_mul_comm, cancel, mul_one] at e
  exact hV.1 _ (V.mul_mem (V.pow_mem ha _) (V.pow_mem hb _)) e

/-- A pointed submonoid of a group with zero satisfying valuation totality. -/
structure ValuationSubmonoid (K : Type*) [CommGroupWithZero K] where
  carrier : Submonoid K
  zero_mem : 0 ∈ carrier
  total : ∀ z : K, z ≠ 0 → z ∈ carrier ∨ z⁻¹ ∈ carrier

namespace ValuationSubmonoid

variable {A : Type*} [CommMonoidWithZero A] (V : ValuationSubmonoid K)

instance : CommMonoidWithZero V.carrier where
  __ := (inferInstance : CommMonoid V.carrier)
  zero := ⟨0, V.zero_mem⟩
  zero_mul x := Subtype.ext (zero_mul (x : K))
  mul_zero x := Subtype.ext (mul_zero (x : K))

def inclusion : V.carrier →*₀ K := { V.carrier.subtype with map_zero' := rfl }

theorem isValuationIn : IsValuationIn V.inclusion where
  injective := Subtype.val_injective
  total z hz := (V.total z hz).imp (fun h => ⟨⟨z,h⟩, rfl⟩) (fun h => ⟨⟨z⁻¹,h⟩, rfl⟩)

def restrict (k : A →*₀ K) (h : ∀ a, k a ∈ V.carrier) : A →*₀ V.carrier where
  toFun a := ⟨k a, h a⟩
  map_zero' := Subtype.ext (map_zero k)
  map_one' := Subtype.ext (map_one k)
  map_mul' a b := Subtype.ext (map_mul k a b)

end ValuationSubmonoid

/-- A specialization of the kernel of a field-valued point has a dominating
valuation monoid in the same pointed group. Its center is exactly the
specified null ideal. -/
theorem exists_valuation_with_center {A : Type*} [CommMonoidWithZero A] (k : A →*₀ K)
    (p : PrimeCongruence A) (hker : ∀ a b, k a = k b → p.relation a b) :
    ∃ (V : ValuationSubmonoid K) (hV : ∀ a, k a ∈ V.carrier),
      ∀ a, IsUnit (V.restrict k hV a) ↔ ¬p.relation a 0 := by
  classical
  let S := p.nullIdeal.primeComplement
  let i := Localization.monoidOf S
  have units (s : S) : IsUnit (k s) := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    exact s.property (hker s 0 (e.trans (map_zero k).symm))
  let l := i.lift₀ k units
  have comm (a : A) : l (i a) = k a :=
    Submonoid.LocalizationMap.lift_eq i (g := k.toMonoidHom) units a
  let M := MonoidHom.mrange l
  let B : Set K := {z | ∃ a : A, p.relation a 0 ∧ k a ≠ 0 ∧ z * k a = 1}
  have sep (z : K) (hz : z ∈ M) : z ∉ B := by
    obtain ⟨c,rfl⟩ := hz
    rintro ⟨a,ha,_,inv⟩
    obtain ⟨⟨b,s⟩,eq⟩ := i.surj c
    have frac : l c * k s = k b :=
      (congrArg (l c * ·) (comm s).symm).trans
        ((map_mul l _ _).symm.trans ((congrArg l eq).trans (comm b)))
    have E : k (b * a) = k s := by
      rw [map_mul, ← frac, mul_right_comm, inv, one_mul]
    have rel : p.relation (b*a) 0 := (mul_zero b) ▸ p.relation.mul (p.relation.refl b) ha
    exact s.property (p.relation.trans (p.relation.symm (hker (b*a) s E)) rel)
  have mul (x : K) (hx : x ∈ B) (y : K) (hy : y ∈ B) : x*y ∈ B := by
    obtain ⟨a,ha,na,ea⟩ := hx
    obtain ⟨b,hb,nb,eb⟩ := hy
    refine ⟨a*b, (zero_mul (0:A)) ▸ p.relation.mul ha hb, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero na nb
    · rw [map_mul, mul_mul_mul_comm, ea, eb, one_mul]
  obtain ⟨W, hM, avoid, total⟩ := exists_total_submonoid_disjoint M B sep mul
  have incl (a : A) : k a ∈ W := hM ⟨i a, comm a⟩
  let V : ValuationSubmonoid K := ⟨W, (map_zero k) ▸ incl 0, total⟩
  refine ⟨V, incl, fun a => ⟨fun hu ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨u, eu⟩ := hu
    have e : (u.val : K) = k a := congrArg Subtype.val eu
    have unitEq : (u.inv : K) * k a = 1 :=
      (congrArg ((u.inv : K) * ·) e.symm).trans (congrArg Subtype.val u.inv_val)
    have na : k a ≠ 0 := fun n => zero_ne_one (α := K)
      ((mul_zero (u.inv : K)).symm.trans ((n ▸ unitEq)))
    exact avoid _ u.inv.property ⟨a, ha, na, unitEq⟩
  · let j := V.restrict l (fun c => hM ⟨c,rfl⟩)
    have e : j (i a) = V.restrict k incl a := Subtype.ext (comm a)
    exact e ▸ ((i.map_units ⟨a,ha⟩).map j)

end Domination
section ResidueExtension

variable {A R : Type*} [CommMonoidWithZero A] [CommMonoidWithZero R]

/-- Extend relations among the nonvanishing coefficients by allowing a pair
of related coefficients as multipliers. -/
private def coefficientRelation (k : A →*₀ R) (p : PrimeCongruence A) : Con R where
  r x y := ∃ a b : p.nullIdeal.primeComplement, p.relation a b ∧ x * k a = y * k b
  iseqv := ⟨fun x => ⟨1,1,p.relation.refl _,rfl⟩,
    fun ⟨a,b,h,e⟩ => ⟨b,a,p.relation.symm h,e.symm⟩,
    fun {x y z} ⟨a,b,hab,e⟩ ⟨c,d,hcd,e'⟩ => by
      use a*c, b*d, p.relation.mul hab hcd
      change x * k (a.val * c.val) = z * k (b.val * d.val)
      rw [map_mul,map_mul,← mul_assoc,e,mul_right_comm, e',mul_right_comm,mul_assoc]⟩
  mul' := by
    rintro x y u v ⟨a,b,hab,e⟩ ⟨c,d,hcd,e'⟩
    use a*c,b*d,p.relation.mul hab hcd
    change x*u*k (a.val*c.val) = y*v*k (b.val*d.val)
    rw [map_mul,map_mul,mul_mul_mul_comm x,mul_mul_mul_comm y,e,e']

private theorem cancel_unit_rel (c : Con R) {t x y : R} (ht : IsUnit t)
    (h : c (t * x) (t * y)) : c x y := by
  let q := congruenceQuotientMap c
  apply (congruenceQuotientMap_eq_iff ..).mp
  apply (ht.map q).isRegular.left
  exact (map_mul q _ _).symm.trans (((congruenceQuotientMap_eq_iff ..).mpr h).trans (map_mul q _ _))

/-- Collapsing nonunits and dividing the units by a specified congruence gives a prime. -/
private def residuePrime [Nontrivial R] (c : Con R) : PrimeCongruence R where
  relation := {
    r := fun x y => (¬IsUnit x ∧ ¬IsUnit y) ∨ (IsUnit x ∧ IsUnit y ∧ c x y)
    iseqv := ⟨fun x => by
        by_cases h : IsUnit x
        · exact Or.inr ⟨h,h,c.refl x⟩
        · exact Or.inl ⟨h,h⟩,
      fun h => h.elim (fun n => Or.inl n.symm) (fun u => Or.inr ⟨u.2.1,u.1,c.symm u.2.2⟩),
      fun h k => by
        rcases h with ⟨hx,hy⟩ | ⟨hx,hy,e⟩ <;> rcases k with ⟨hy',hz⟩ | ⟨hy',hz,e'⟩
        · exact Or.inl ⟨hx,hz⟩
        · exact (hy hy').elim
        · exact (hy' hy).elim
        · exact Or.inr ⟨hx,hz,c.trans e e'⟩⟩
    mul' := by
      rintro a b d e h k
      rcases h with ⟨ha,hb⟩ | ⟨ha,hb,h⟩
      · exact Or.inl ⟨fun u => ha ((Commute.all _ _).isUnit_mul_iff.mp u).1,
          fun u => hb ((Commute.all _ _).isUnit_mul_iff.mp u).1⟩
      rcases k with ⟨hd,he⟩ | ⟨hd,he,k⟩
      · exact Or.inl ⟨fun u => hd ((Commute.all _ _).isUnit_mul_iff.mp u).2,
          fun u => he ((Commute.all _ _).isUnit_mul_iff.mp u).2⟩
      · exact Or.inr ⟨ha.mul hd,hb.mul he,c.mul h k⟩ }
  proper h := h.elim (fun n => n.2 isUnit_one) (fun u => not_isUnit_zero u.1)
  cancel t a b e := by
    by_cases ht : IsUnit t
    · right
      rcases e with ⟨ha,hb⟩ | ⟨ua,ub,h⟩
      · exact Or.inl ⟨fun u => ha (ht.mul u), fun u => hb (ht.mul u)⟩
      · exact Or.inr ⟨((Commute.all _ _).isUnit_mul_iff.mp ua).2,
          ((Commute.all _ _).isUnit_mul_iff.mp ub).2,cancel_unit_rel c ht h⟩
    · exact Or.inl (Or.inl ⟨ht, not_isUnit_zero⟩)

/-- Matching the null ideal suffices to extend the full prime relation,
provided the original kernel is contained in it. -/
theorem exists_prime_over_center [Nontrivial R] (k : A →*₀ R) (p : PrimeCongruence A)
    (hker : ∀ a b, k a = k b → p.relation a b)
    (hunit : ∀ a, IsUnit (k a) ↔ ¬p.relation a 0) :
    ∃ q : PrimeCongruence R, PrimeCongruence.comap k q = p ∧
      ∀ z, q.relation z 0 ↔ ¬IsUnit z := by
  let q := residuePrime (coefficientRelation k p)
  refine ⟨q, PrimeCongruence.ext (fun x y => ?_), fun z => ?_⟩
  · constructor
    · rintro (⟨hx,hy⟩ | ⟨_,_,a,b,hab,e⟩)
      · have ex := not_congr (hunit x)
        have ey := not_congr (hunit y)
        exact p.relation.trans (not_not.mp (ex.mp hx)) (p.relation.symm (not_not.mp (ey.mp hy)))
      · have prod := hker (x*a) (y*b) ((map_mul k _ _).trans (e.trans (map_mul k _ _).symm))
        have H : p.relation (a.val*x) (a.val*y) := by
          rw [mul_comm a.val x,mul_comm a.val y]
          exact p.relation.trans prod (p.relation.mul (p.relation.refl y) (p.relation.symm hab))
        exact (p.cancel a x y H).resolve_left a.property
    · intro h
      by_cases hx : p.relation x 0
      · have hy := p.relation.trans (p.relation.symm h) hx
        exact Or.inl ⟨fun u => (hunit x).mp u hx,fun u => (hunit y).mp u hy⟩
      · have hy : ¬p.relation y 0 := fun e => hx (p.relation.trans h e)
        exact Or.inr ⟨(hunit x).mpr hx,(hunit y).mpr hy,⟨y,hy⟩,⟨x,hx⟩,
          p.relation.symm h,mul_comm _ _⟩
  · exact ⟨fun h => h.elim And.left (fun u => (not_isUnit_zero u.2.1).elim),
      fun h => Or.inl ⟨h,not_isUnit_zero⟩⟩

end ResidueExtension

/-- Every specialization of the kernel of a field-valued point is exactly
the contraction of a prime congruence on a dominating valuation monoid. -/
theorem exists_valuation_realizing_specialization {A : Type*} [CommMonoidWithZero A]
    (k : A →*₀ K) (p : PrimeCongruence A) (hker : ∀ a b, k a = k b → p.relation a b) :
    ∃ (V : ValuationSubmonoid K) (g : A →*₀ V.carrier) (q : PrimeCongruence V.carrier),
      V.inclusion.comp g = k ∧ PrimeCongruence.comap g q = p ∧
        ∀ x, q.relation x 0 ↔ ¬IsUnit x := by
  obtain ⟨V, hV, hu⟩ := exists_valuation_with_center k p hker
  let g := V.restrict k hV
  have : Nontrivial V.carrier := V.isValuationIn.nontrivial
  obtain ⟨q, eq, supp⟩ := exists_prime_over_center g p
    (fun a b h => hker a b (congrArg Subtype.val h)) hu
  exact ⟨V, g, q, MonoidWithZeroHom.ext (fun _ => rfl), eq, supp⟩

end NagataVerification
