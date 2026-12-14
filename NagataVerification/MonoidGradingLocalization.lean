import NagataVerification.MProjStructure

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace NagataVerification.MonoidGrading
variable {R : Type*} [CommMonoidWithZero R] (G : MonoidGrading R)
variable (s : R) (hs : G.Homogeneous 0 s)
noncomputable section

/-- Homogeneity after inverting a degree-zero element is witnessed by a
homogeneous numerator of the same degree. -/
def LocalizedHomogeneous (n : ℕ) (z : Localization.Away s) : Prop :=
  ∃ (m : ℕ) (a : R), G.Homogeneous n a ∧ z * (awayHom s s)^m = awayHom s a

theorem localizedHomogeneous_zero (n : ℕ) : G.LocalizedHomogeneous s n 0 :=
  ⟨0,0,G.homogeneous_zero _,by simp⟩

theorem localizedHomogeneous_map {n : ℕ} {a : R} (ha : G.Homogeneous n a) :
    G.LocalizedHomogeneous s n (awayHom s a) := ⟨0,a,ha,by simp⟩

private theorem localized_exists (z : Localization.Away s) : ∃ n, G.LocalizedHomogeneous s n z := by
  obtain ⟨⟨a,t⟩,eq⟩ := (Localization.Away.monoidOf s).surj z
  obtain ⟨m,hm⟩ := t.property
  have num : ∃ n, G.Homogeneous n a := by
    by_cases h : a = 0
    · exact ⟨0,h ▸ G.homogeneous_zero 0⟩
    · exact ⟨G.degree ⟨a,h⟩,fun _ => rfl⟩
  obtain ⟨n,hn⟩ := num
  refine ⟨n,m,a,hn,?_⟩
  change z * (Localization.Away.monoidOf s) s ^ m = (Localization.Away.monoidOf s) a
  simpa only [← hm,map_pow] using eq

include hs in
/-- Equality of nonzero fractions forces equality of the numerator degrees.
Clearing denominators is valid even when s is a zero divisor. -/
theorem localized_degree_unique {z : Localization.Away s} (hz : z ≠ 0)
    {n k : ℕ} (hn : G.LocalizedHomogeneous s n z) (hk : G.LocalizedHomogeneous s k z) : n = k := by
  obtain ⟨m,a,ha,ea⟩ := hn
  obtain ⟨l,b,hb,eb⟩ := hk
  have unit : IsUnit (awayHom s s) := (Localization.Away.monoidOf s).map_units
    ⟨s,Submonoid.mem_powers _⟩
  have eq : awayHom s (s^l*a) = awayHom s (s^m*b) := by
    simp only [map_mul,map_pow,← ea,← eb]
    ac_rfl
  obtain ⟨⟨_,r,rfl⟩,er⟩ := (Localization.Away.monoidOf s).exists_of_eq eq
  have nonzero : s^r*(s^l*a) ≠ 0 := by
    intro h
    have e := congrArg (awayHom s) h
    simp only [map_zero,map_mul,map_pow,← ea] at e
    have e' : z * (awayHom s s)^(r+l+m) = 0 := by
      simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using e
    exact hz (((unit.pow _).mul_left_inj).mp (e'.trans (zero_mul _).symm))
  have hna : G.Homogeneous n (s^r*(s^l*a)) := by
    simpa using Homogeneous.mul G (Homogeneous.pow G hs r)
      (Homogeneous.mul G (Homogeneous.pow G hs l) ha)
  have hkb : G.Homogeneous k (s^r*(s^m*b)) := by
    simpa using Homogeneous.mul G (Homogeneous.pow G hs r)
      (Homogeneous.mul G (Homogeneous.pow G hs m) hb)
  exact (hna nonzero).symm.trans ((er.symm ▸ hkb) nonzero)

private def localizedDegree (z : {z : Localization.Away s // z ≠ 0}) : ℕ :=
  (G.localized_exists s z.val).choose

private theorem localizedDegree_spec (z : {z : Localization.Away s // z ≠ 0}) :
    G.LocalizedHomogeneous s (G.localizedDegree s z) z.val :=
  (G.localized_exists s z.val).choose_spec

/-- The nonnegative grading induced on R[1/s]. -/
def localizationGrading : MonoidGrading (Localization.Away s) where
  degree := G.localizedDegree s
  degree_one h := G.localized_degree_unique s hs h (G.localizedDegree_spec s ⟨1,h⟩)
    (by simpa using G.localizedHomogeneous_map s G.homogeneous_one)
  degree_mul x y h := by
    obtain ⟨m,a,ha,ea⟩ := G.localizedDegree_spec s ⟨x,left_ne_zero_of_mul h⟩
    obtain ⟨n,b,hb,eb⟩ := G.localizedDegree_spec s ⟨y,right_ne_zero_of_mul h⟩
    apply G.localized_degree_unique s hs h (G.localizedDegree_spec s ⟨x*y,h⟩)
    exact ⟨m+n,a*b,Homogeneous.mul G ha hb,by rw [pow_add,mul_mul_mul_comm,ea,eb,map_mul]⟩

theorem localizationGrading_homogeneous_iff (n : ℕ) (z : Localization.Away s) :
    (G.localizationGrading s hs).Homogeneous n z ↔ G.LocalizedHomogeneous s n z := by
  by_cases h : z = 0
  · subst z
    exact ⟨fun _ => G.localizedHomogeneous_zero s n,fun _ =>
      (G.localizationGrading s hs).homogeneous_zero n⟩
  · constructor
    · intro hn
      exact hn h ▸ G.localizedDegree_spec s ⟨z,h⟩
    · intro hn _
      exact G.localized_degree_unique s hs h (G.localizedDegree_spec s ⟨z,h⟩) hn

theorem localizationGrading_map {n : ℕ} {a : R} (ha : G.Homogeneous n a) :
    (G.localizationGrading s hs).Homogeneous n (awayHom s a) :=
  (G.localizationGrading_homogeneous_iff s hs _ _).mpr (G.localizedHomogeneous_map s ha)

/-- Localization carries a homogeneous term to a term of the same degree. -/
def localizationTerm : G.Term →* (G.localizationGrading s hs).Term where
  toFun t := ⟨(awayHom s t.val.1,t.val.2),G.localizationGrading_map s hs t.property⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)

end
end NagataVerification.MonoidGrading
