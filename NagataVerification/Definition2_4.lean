import NagataVerification.PointedMonoidSchemes

set_option linter.style.header false

/-! # Definition 2.4 — pointed ideals and prime ideals -/

namespace NagataVerification

variable {A : Type*} [CommMonoidWithZero A]

/-- A pointed subset stable under the regular action of the monoid. -/
abbrev PointedIdeal (A : Type*) [CommMonoidWithZero A] :=
  {I : SemigroupIdeal A // 0 ∈ I}

namespace PointedIdeal

/-- Taking the union of the underlying sets preserves pointed ideals. -/
def union (I J : PointedIdeal A) : PointedIdeal A :=
  ⟨{ carrier := (I.val : Set A) ∪ (J.val : Set A)
     smul_mem' := fun a _ h => h.elim (fun hI => Or.inl (I.val.mul_mem a hI))
       (fun hJ => Or.inr (J.val.mul_mem a hJ)) }, Or.inl I.property⟩

@[simp] theorem mem_union (I J : PointedIdeal A) (a : A) :
    a ∈ (I.union J).val ↔ a ∈ I.val ∨ a ∈ J.val := Iff.rfl

/-- The zero term handles the empty generating family as well. -/
theorem mem_generated_iff (S : Set A) (a : A) :
    a ∈ SemigroupIdeal.closure (insert 0 S) ↔ a = 0 ∨ ∃ b ∈ S, ∃ c : A, c * b = a := by
  rw [SemigroupIdeal.mem_closure'']
  constructor
  · rintro ⟨c, b, hb, rfl⟩
    rcases hb with rfl | hs
    · exact Or.inl (mul_zero c)
    · exact Or.inr ⟨b, hs, c, rfl⟩
  · rintro (rfl | ⟨b, hb, c, rfl⟩)
    · exact ⟨1, 0, Set.mem_insert _ _, mul_zero _⟩
    · exact ⟨c, b, Set.mem_insert_of_mem _ hb, rfl⟩

/-- A proper pointed ideal is prime precisely when its complement is closed
under products. The complement then contains the unit. -/
theorem prime_iff (I : PointedIdeal A) :
    (∃ p : PointedMonoidSpectrum A, p.asIdeal = I.val) ↔
      1 ∉ I.val ∧ ∀ a b : A, a ∉ I.val → b ∉ I.val → a * b ∉ I.val := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact ⟨p.one_notMem, fun a b ha hb h => (p.prime a b h).elim ha hb⟩
  · rintro ⟨h1, hmul⟩
    refine ⟨⟨I.val, I.property, h1, fun a b h => ?_⟩, rfl⟩
    by_cases ha : a ∈ I.val
    · exact Or.inl ha
    · exact Or.inr (by_contra fun hb => hmul a b ha hb h)

/-- Every proper ideal is contained in the ideal of nonunits. This proves
maximality and uniqueness among all proper ideals, including nonprime ones. -/
theorem le_nonunits_of_proper [Nontrivial A] (I : PointedIdeal A) (hI : 1 ∉ I.val) :
    I.val ≤ (PointedMonoidSpectrum.maximalPoint (A := A)).asIdeal := by
  intro a ha hu
  obtain ⟨v, rfl⟩ := hu
  have h := I.val.mul_mem (↑(v⁻¹) : A) ha
  exact hI (by simpa using h)

end PointedIdeal
end NagataVerification
