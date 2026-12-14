import NagataVerification.MonoidGradingLocalization
import NagataVerification.GradedProjectiveQuotient

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace NagataVerification.MonoidGrading
variable {R : Type*} [CommMonoidWithZero R] (G : MonoidGrading R)
variable (s : R) (hs : G.Homogeneous 0 s)
noncomputable section

private abbrev L := Localization.Away s
private abbrev H := G.localizationGrading s hs
private abbrev term (t : G.Term) : (H G s hs).Term :=
  ⟨(awayHom s t.val.1,t.val.2),G.localizationGrading_map s hs t.property⟩

/-- The ordinary map R[1/f] → R[1/s][1/f]. -/
def localizationChartRaw (f : R) : Localization.Away f →*₀ Localization.Away (awayHom s f) :=
  (Localization.Away.monoidOf f).lift₀ ((awayHom (awayHom s f)).comp (awayHom s)) (by
    rintro ⟨_,n,rfl⟩
    change IsUnit (awayHom (awayHom s f) (awayHom s (f^n)))
    rw [map_pow,map_pow]
    exact ((Localization.Away.monoidOf (awayHom s f)).map_units
      ⟨awayHom s f,Submonoid.mem_powers _⟩).pow n)

@[simp] theorem localizationChartRaw_base (f a : R) :
    localizationChartRaw s f (awayHom f a) = awayHom (awayHom s f) (awayHom s a) :=
  Submonoid.LocalizationMap.lift_eq _ _ _

/-- The map on homogeneous chart coordinates keeps the same numerator and denominator. -/
def localizationChartMap (t : G.Term) : Term.chart G t →*₀ Term.chart (H G s hs) (term G s hs t) where
  toFun z := ⟨localizationChartRaw s t.val.1 z.val,by
    obtain ⟨n,a,ha,eq⟩ := z.property
    refine ⟨n,awayHom s a,G.localizationGrading_map s hs ha,?_⟩
    change localizationChartRaw s t.val.1 z.val *
      (awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n =
        awayHom (awayHom s t.val.1) (awayHom s a)
    simpa only [map_mul,map_pow,localizationChartRaw_base] using
      congrArg (localizationChartRaw s t.val.1) eq⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Degree-zero coefficients extend along the localization homomorphism. -/
def localizationZeroPart : G.zeroPart →*₀ (H G s hs).zeroPart where
  toFun x := ⟨awayHom s x.val,G.localizationGrading_map s hs x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp] theorem localizationChartMap_coefficient (t : G.Term) (x : G.zeroPart) :
    G.localizationChartMap s hs t (G.coefficient t x) =
      (H G s hs).coefficient (term G s hs t) (G.localizationZeroPart s hs x) :=
  Subtype.ext (localizationChartRaw_base s t.val.1 x.val)

private theorem localized_unit : IsUnit (G.localizationZeroPart s hs ⟨s,hs⟩) := by
  let inv : (H G s hs).zeroPart := ⟨fraction s 1 1,
    (G.localizationGrading_homogeneous_iff s hs _ _).mpr
      ⟨1,1,G.homogeneous_one,fraction_spec s 1 1⟩⟩
  apply IsUnit.of_mul_eq_one inv
  apply Subtype.ext
  change awayHom s s * fraction s 1 1 = 1
  simpa only [pow_one,map_one,mul_comm] using fraction_spec s 1 1

/-- The image of s is already invertible in every chart after localization. -/
theorem localizationChartMap_unit (t : G.Term) :
    IsUnit (G.localizationChartMap s hs t (G.coefficient t ⟨s,hs⟩)) := by
  rw [localizationChartMap_coefficient]
  exact (G.localized_unit s hs).map ((H G s hs).coefficient (term G s hs t))

/-- An equality after the two localizations can be cleared by a power of s
inside R[1/f], since f is already invertible there. -/
theorem localizationChartRaw_clear (f : R) {x y : Localization.Away f}
    (eq : localizationChartRaw s f x = localizationChartRaw s f y) :
    ∃ n : ℕ, (awayHom f s)^n*x = (awayHom f s)^n*y := by
  obtain ⟨a,b,c,hx,hy⟩ := (Localization.Away.monoidOf f).surj₂ x y
  change x * awayHom f c = awayHom f a at hx
  change y * awayHom f c = awayHom f b at hy
  have hab : awayHom (awayHom s f) (awayHom s a) = awayHom (awayHom s f) (awayHom s b) := by
    rw [← localizationChartRaw_base s f a,← localizationChartRaw_base s f b,← hx,← hy,
      map_mul,map_mul,eq]
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := (Localization.Away.monoidOf (awayHom s f)).exists_of_eq hab
  have ab : awayHom s (f^k*a) = awayHom s (f^k*b) := by
    simpa only [map_mul,map_pow] using hk
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (Localization.Away.monoidOf s).exists_of_eq ab
  have e := congrArg (awayHom f) hn
  simp only [map_mul,map_pow,← hx,← hy] at e
  refine ⟨n,((Localization.Away.monoidOf f).map_units c).isRegular.right ?_⟩
  apply (((Localization.Away.monoidOf f).map_units ⟨f,Submonoid.mem_powers _⟩).pow k).isRegular.left
  change (Localization.Away.monoidOf f) f ^ k * ((awayHom f s)^n*x *
    (Localization.Away.monoidOf f) c) = (Localization.Away.monoidOf f) f ^ k *
      ((awayHom f s)^n*y * (Localization.Away.monoidOf f) c)
  change (Localization.Away.monoidOf f) s ^ n * ((Localization.Away.monoidOf f) f ^ k *
    (x * (Localization.Away.monoidOf f) c)) = _ at e
  convert e using 1 <;> ac_rfl

/-- The chart over R[1/s] is the localization of the original chart at s. -/
def localizationChart (t : G.Term) :
    Submonoid.LocalizationMap.AwayMap (G.coefficient t ⟨s,hs⟩)
      (Term.chart (H G s hs) (term G s hs t)) :=
  (G.localizationChartMap s hs t).toMonoidHom.toLocalizationMap
    (fun z => by
      obtain ⟨n,hn⟩ := z.property
      change IsUnit (G.localizationChartMap s hs t (z : Term.chart G t))
      rw [← hn,map_pow]
      exact (G.localizationChartMap_unit s hs t).pow n)
    (by
      intro z
      obtain ⟨n,b,hb,hz⟩ := z.property
      obtain ⟨m,a,ha,ea⟩ := (G.localizationGrading_homogeneous_iff s hs _ _).mp hb
      let v : Term.chart G t := ⟨fraction t.val.1 n a,n,a,ha,fraction_spec _ _ _⟩
      refine ⟨⟨v,⟨(G.coefficient t ⟨s,hs⟩)^m,m,rfl⟩⟩,Subtype.ext ?_⟩
      change (z.val : Localization.Away (awayHom s t.val.1)) *
        localizationChartRaw s t.val.1 ((awayHom t.val.1 s)^m) =
        localizationChartRaw s t.val.1 v.val
      rw [map_pow,localizationChartRaw_base]
      have unit : IsUnit ((awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n) :=
        ((Localization.Away.monoidOf (awayHom s t.val.1)).map_units
          ⟨awayHom s t.val.1,Submonoid.mem_powers _⟩).pow n
      apply unit.isRegular.right
      change ((z.val : Localization.Away (awayHom s t.val.1)) *
        (awayHom (awayHom s t.val.1) (awayHom s s))^m) *
        (awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n =
          localizationChartRaw s t.val.1 v.val *
            (awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n
      have ev := congrArg (localizationChartRaw s t.val.1) (fraction_spec t.val.1 n a)
      simp only [map_mul,map_pow,localizationChartRaw_base] at ev
      change (z.val : Localization.Away (awayHom s t.val.1)) *
        (awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n = awayHom (awayHom s t.val.1) b at hz
      calc
        _ = ((z.val : Localization.Away (awayHom s t.val.1)) * (awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n) *
            (awayHom (awayHom s t.val.1) (awayHom s s))^m := by ac_rfl
        _ = awayHom (awayHom s t.val.1) b *
            (awayHom (awayHom s t.val.1) (awayHom s s))^m := by rw [hz]
        _ = awayHom (awayHom s t.val.1) (awayHom s a) := by rw [← map_pow,← map_mul,ea]
        _ = _ := ev.symm)
    (by
      intro x y eq
      obtain ⟨n,hn⟩ := localizationChartRaw_clear s t.val.1 (congrArg Subtype.val eq)
      exact ⟨⟨(G.coefficient t ⟨s,hs⟩)^n,n,rfl⟩,Subtype.ext hn⟩)

/-- The affine-chart isomorphism in Construction 2.35. -/
def localizationChartEquiv (t : G.Term) :
    Localization.Away (G.coefficient t ⟨s,hs⟩) ≃*
      Term.chart (H G s hs) (term G s hs t) :=
  (Localization.Away.monoidOf _).mulEquivOfLocalizations (G.localizationChart s hs t)

/-- The chart maps agree with functoriality for graded homomorphisms. -/
theorem localizationChartMap_eq_mapChart (t : G.Term) :
    G.localizationChartMap s hs t =
      G.mapChart (G.localizationGrading s hs) (awayHom s)
        (G.localizationGrading_map s hs) (s := t) rfl := rfl

/-- Localization commutes with the maps on overlaps of homogeneous charts. -/
theorem localizationChartMap_restrict {t v : G.Term} (h : t ∣ v)
    (k : G.localizationTerm s hs t ∣ G.localizationTerm s hs v) :
    ((G.localizationGrading s hs).termRestrict k).comp (G.localizationChartMap s hs t) =
      (G.localizationChartMap s hs v).comp (G.termRestrict h) :=
  G.mapChart_restrict _ (awayHom s) (G.localizationGrading_map s hs) rfl rfl h k

/-- The ratio defining a chart intersection is unchanged by localization. -/
theorem localizationChartMap_ratio (t v : G.Term) :
    G.localizationChartMap s hs t (G.termRatio t v) =
      (G.localizationGrading s hs).termRatio (G.localizationTerm s hs t)
        (G.localizationTerm s hs v) :=
  G.mapChart_ratio _ (awayHom s) (G.localizationGrading_map s hs) t v

@[simp] theorem localizationChartEquiv_base (t : G.Term) (z : Term.chart G t) :
    G.localizationChartEquiv s hs t (awayHom (G.coefficient t ⟨s,hs⟩) z) =
      G.localizationChartMap s hs t z :=
  Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf _)
    (G.localizationChart s hs t).map_units z

/-- On fractions, (a/f^n)/s^m maps to (a/s^m)/f^n. -/
theorem localizationChartEquiv_fraction (t : G.Term) (n m : ℕ) (a : R)
    (ha : G.Homogeneous (n*t.val.2.toAdd) a) :
    (G.localizationChartEquiv s hs t
      (fraction (G.coefficient t ⟨s,hs⟩) m
        (⟨fraction t.val.1 n a,n,a,ha,fraction_spec _ _ _⟩ : Term.chart G t))).val =
      fraction (awayHom s t.val.1) n (fraction s m a) := by
  let z : Term.chart G t := ⟨fraction t.val.1 n a,n,a,ha,fraction_spec _ _ _⟩
  let e := G.localizationChartEquiv s hs t
  let c := G.coefficient t ⟨s,hs⟩
  have he := congrArg e (fraction_spec c m z)
  have hc : e (awayHom c c) = G.localizationChartMap s hs t c :=
    G.localizationChartEquiv_base s hs t c
  have hz0 : e (awayHom c z) = G.localizationChartMap s hs t z :=
    G.localizationChartEquiv_base s hs t z
  simp only [map_mul,map_pow,hc,hz0] at he
  have hev := congrArg Subtype.val he
  have uf : IsUnit (awayHom (awayHom s t.val.1) (awayHom s t.val.1)) :=
    (Localization.Away.monoidOf _).map_units ⟨_,Submonoid.mem_powers _⟩
  have us : IsUnit (awayHom (awayHom s t.val.1) (awayHom s s)) :=
    ((Localization.Away.monoidOf s).map_units ⟨s,Submonoid.mem_powers _⟩).map
      (awayHom (awayHom s t.val.1))
  apply (us.pow m).isRegular.right
  apply (uf.pow n).isRegular.right
  change ((e (fraction c m z)).val * (awayHom (awayHom s t.val.1) (awayHom s s))^m) *
      (awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n =
    (fraction (awayHom s t.val.1) n (fraction s m a) *
      (awayHom (awayHom s t.val.1) (awayHom s s))^m) *
        (awayHom (awayHom s t.val.1) (awayHom s t.val.1))^n
  change (e (fraction c m z)).val * (localizationChartRaw s t.val.1 (awayHom t.val.1 s))^m =
    localizationChartRaw s t.val.1 z.val at hev
  rw [localizationChartRaw_base] at hev
  rw [hev]
  have hz := congrArg (localizationChartRaw s t.val.1) (fraction_spec t.val.1 n a)
  simp only [map_mul,map_pow,localizationChartRaw_base] at hz
  change localizationChartRaw s t.val.1 (fraction t.val.1 n a) * _ = _
  rw [hz,mul_right_comm,fraction_spec,← map_pow,← map_mul,fraction_spec]

end
end NagataVerification.MonoidGrading
