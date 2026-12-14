import NagataVerification.Construction2_39
import NagataVerification.MonoidGrading

set_option linter.style.header false

/-! # The canonical grading on the pointed Rees monoid -/

namespace NagataVerification.ReesMonoid

variable {A : Type*} [CommMonoidWithZero A] (S : Set A)

private noncomputable def representative (x : Graded S) : Term S :=
  Classical.choose (Con.mk'_surjective (c := wedgeRelation S) x)

private theorem representative_eq (x : Graded S) : ofTerm S (representative S x) = x :=
  Classical.choose_spec (Con.mk'_surjective (c := wedgeRelation S) x)

private def degree (p : Term S) : ℕ := p.val.2.toAdd

theorem ofTerm_eq_zero_iff (p : Term S) : ofTerm S p = 0 ↔ p.val.1 = 0 := by
  let z : Term S := ⟨(0, Multiplicative.ofAdd 0), Set.mem_univ 0⟩
  change ofTerm S p = ofTerm S z ↔ _
  rw [ofTerm_eq_iff]
  exact ⟨And.left, fun hp => ⟨hp, fun h => (h hp).elim⟩⟩

private theorem representative_degree (p : Term S) (h : ofTerm S p ≠ 0) :
    degree S (representative S (ofTerm S p)) = degree S p := by
  have H := (ofTerm_eq_iff S p _).mp (representative_eq S (ofTerm S p)).symm
  exact (H.2 (fun hp => h ((ofTerm_eq_zero_iff S p).mpr hp))).symm

/-- The degree of a nonzero class is independent of its homogeneous representative. -/
noncomputable def grading : MonoidGrading (Graded S) where
  degree x := degree S (representative S x.val)
  degree_one h := representative_degree S 1 h
  degree_mul x y h := by
    obtain ⟨p,rfl⟩ := (Con.mk'_surjective (c := wedgeRelation S)) x
    obtain ⟨q,rfl⟩ := (Con.mk'_surjective (c := wedgeRelation S)) y
    change degree S (representative S (ofTerm S (p * q))) = _
    rw [representative_degree S (p * q) h, representative_degree S p (left_ne_zero_of_mul h),
      representative_degree S q (right_ne_zero_of_mul h)]
    rfl

theorem homogeneous_ofTerm (p : Term S) : (grading S).Homogeneous (degree S p) (ofTerm S p) :=
  fun h => representative_degree S p h

theorem homogeneous_gen (u : S) : (grading S).Homogeneous 1 (gen S u) :=
  homogeneous_ofTerm S (genTerm S u)

/-- The chart obtained from the grading definition of MProj agrees as a submonoid
of the actual localization with the range of the homogeneous fraction map. -/
theorem degreeZeroChart_eq (u : S) :
    (grading S).degreeZeroChart (gen S u) 1 = degreeZero S u := by
  ext z
  let f := Localization.Away.monoidOf (gen S u)
  let t : Submonoid.powers (gen S u) := ⟨_,Submonoid.mem_powers _⟩
  constructor
  · rintro ⟨n,x,hx,eq⟩
    obtain ⟨p,rfl⟩ := (Con.mk'_surjective (c := wedgeRelation S)) x
    by_cases hp : ofTerm S p = 0
    · have h : z * (f (gen S u)) ^ n = 0 := by
        change z * (f (gen S u)) ^ n = f (ofTerm S p) at eq
        simpa only [hp, map_zero] using eq
      have hz : z = 0 := ((f.map_units t).pow n).isRegular.right <|
        h.trans (zero_mul _).symm
      exact hz ▸ (0 : degreeZero S u).property
    · have H := hx hp
      change degree S (representative S (ofTerm S p)) = n * 1 at H
      have hn := (representative_degree S p hp).symm.trans (H.trans (Nat.mul_one n))
      refine ⟨p, ?_⟩
      change f.mk' (ofTerm S p) (t ^ degree S p) = z
      apply Eq.symm
      apply f.eq_mk'_iff_mul_eq.mpr
      change z * f ((gen S u) ^ degree S p) = _
      rw [map_pow, hn]
      exact eq
  · rintro ⟨p,rfl⟩
    refine ⟨degree S p,ofTerm S p,by simpa only [Nat.mul_one] using homogeneous_ofTerm S p,?_⟩
    change f.mk' (ofTerm S p) (t ^ degree S p) * (f (gen S u)) ^ degree S p = f (ofTerm S p)
    simpa only [SubmonoidClass.coe_pow, map_pow] using f.mk'_spec (ofTerm S p) (t ^ degree S p)

/-- Every nonzero positive-degree Rees monomial is divisible by a degree-one
generator. Thus any homogeneous prime omitting the monomial also omits a generator. -/
theorem exists_generator_factor {x : Graded S} {n : ℕ} (hx : x ≠ 0) (hn : 0 < n)
    (hom : (grading S).Homogeneous n x) :
    ∃ (u : S) (y : Graded S), (grading S).Homogeneous (n - 1) y ∧ x = gen S u * y := by
  obtain ⟨p,rfl⟩ := (Con.mk'_surjective (c := wedgeRelation S)) x
  have h := hom hx
  change degree S (representative S (ofTerm S p)) = n at h
  have hp := (representative_degree S p hx).symm.trans h
  rcases p with ⟨⟨a,i⟩, ha⟩
  change i.toAdd = n at hp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change a ∈ reesCoefficients S i.toAdd at ha
  rw [hp, hm] at ha
  obtain ⟨u, hu, b, hb, eq⟩ := ha
  let q : Term S := ⟨(b, Multiplicative.ofAdd m), hb⟩
  refine ⟨⟨u,hu⟩, ofTerm S q, ?_, ?_⟩
  · have hm' : n - 1 = m := by omega
    rw [hm']
    exact homogeneous_ofTerm S q
  change ofTerm S _ = ofTerm S ((genTerm S ⟨u,hu⟩) * q)
  apply (ofTerm_eq_iff S _ _).mpr
  refine ⟨eq.symm, fun _ => ?_⟩
  change i.toAdd = 1 + m
  omega

end NagataVerification.ReesMonoid
