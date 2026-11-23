import NagataVerification.MonoidGrading
import Mathlib.Tactic.Ring

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Canonical localization overlaps of the homogeneous charts of MProj -/

namespace NagataVerification.MonoidGrading

variable {R : Type*} [CommMonoidWithZero R]

noncomputable section

private abbrev loc (f : R) := Localization.Away.monoidOf f

/-- The ordinary restriction from R[1/f] to R[1/(fg)]. -/
def awayRestrict (f g : R) : Localization.Away f →*₀ Localization.Away (f*g) := by
  let h := Submonoid.LocalizationMap.awayToAwayRight f (loc f) g (loc (f*g))
  refine { h with map_zero' := ?_ }
  have eq : h ((loc f) 0) = (loc (f*g)) 0 :=
    Submonoid.LocalizationMap.AwayMap.lift_eq _ _ _ _
  change h 0 = 0
  simpa only [map_zero] using eq

@[simp] theorem awayRestrict_base (f g x : R) :
    awayRestrict f g (awayHom f x) = awayHom (f*g) x := by
  change (Submonoid.LocalizationMap.awayToAwayRight f (loc f) g (loc (f*g))) ((loc f) x) = (loc (f*g)) x
  exact Submonoid.LocalizationMap.AwayMap.lift_eq _ _ _ _

private theorem survives_unit (f : R) : IsUnit (awayHom f f) :=
  (loc f).map_units ⟨f,Submonoid.mem_powers f⟩

private theorem left_unit (f g : R) : IsUnit (awayHom (f*g) f) := by
  apply isUnit_of_mul_isUnit_left (y := awayHom (f*g) g)
  simpa only [← map_mul] using survives_unit (f*g)

private theorem right_unit (f g : R) : IsUnit (awayHom (f*g) g) := by
  apply isUnit_of_mul_isUnit_right (x := awayHom (f*g) f)
  simpa only [← map_mul] using survives_unit (f*g)

/-- Two ordinary fractions agreeing after inversion of fg already agree after
multiplication by a power of g in R[1/f]. -/
theorem exists_pow_mul_eq_of_awayRestrict_eq (f g : R) {x y : Localization.Away f}
    (eq : awayRestrict f g x = awayRestrict f g y) :
    ∃ n : ℕ, (awayHom f g)^n * x = (awayHom f g)^n * y := by
  obtain ⟨a,b,c,hx,hy⟩ := (loc f).surj₂ x y
  change x * awayHom f c = awayHom f a at hx
  change y * awayHom f c = awayHom f b at hy
  have hab : awayHom (f*g) a = awayHom (f*g) b := by
    rw [← awayRestrict_base f g a, ← awayRestrict_base f g b, ← hx, ← hy,
      map_mul, map_mul, eq]
  obtain ⟨⟨w,n,rfl⟩,hw⟩ := (loc (f*g)).exists_of_eq hab
  have h := congrArg (awayHom f) hw
  change awayHom f ((f*g)^n*a) = awayHom f ((f*g)^n*b) at h
  simp only [map_mul, map_pow, mul_pow, ← hx, ← hy] at h
  refine ⟨n, ((loc f).map_units c).isRegular.right ?_⟩
  apply ((survives_unit f).pow n).isRegular.left
  change (awayHom f f)^n * (((awayHom f g)^n*x)*awayHom f c) =
    (awayHom f f)^n * (((awayHom f g)^n*y)*awayHom f c)
  simpa only [mul_assoc] using h

variable (G : MonoidGrading R)

/-- Restrict a degree-zero fraction along D₊(fg) ⊆ D₊(f). -/
def chartRestrict (f g : R) (d e : ℕ) (hg : G.Homogeneous e g) :
    G.DegreeZeroChart f d →*₀ G.DegreeZeroChart (f*g) (d+e) where
  toFun z := ⟨awayRestrict f g z, by
    obtain ⟨n,x,hx,hz⟩ := z.property
    refine ⟨n,x*g^n,by simpa only [Nat.mul_add] using Homogeneous.mul G hx (Homogeneous.pow G hg n),?_⟩
    have h := congrArg (awayRestrict f g) hz
    simp only [map_mul,map_pow,awayRestrict_base] at h
    rw [map_mul, mul_pow, ← mul_assoc, h, map_mul, map_pow]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

@[simp] theorem chartRestrict_val (f g : R) (d e : ℕ) (hg : G.Homogeneous e g)
    (z : G.DegreeZeroChart f d) :
    (G.chartRestrict f g d e hg z).val = awayRestrict f g z.val := rfl

/-- The ordinary fraction with denominator f raised to the given exponent. -/
def fraction (f : R) (n : ℕ) (x : R) : Localization.Away f :=
  (loc f).mk' x ⟨f^n,n,rfl⟩

theorem fraction_spec (f : R) (n : ℕ) (x : R) :
    fraction f n x * (awayHom f f)^n = awayHom f x := by
  rw [← map_pow]
  exact (loc f).mk'_spec _ _

/-- The chart ratio g^d/f^e. Inverting this realizes the overlap with D₊(g). -/
def ratio (f g : R) (d e : ℕ) (hg : G.Homogeneous e g) : G.DegreeZeroChart f d :=
  ⟨fraction f e (g^d),e,g^d,by simpa only [Nat.mul_comm] using Homogeneous.pow G hg d,
    fraction_spec f e (g^d)⟩

theorem ratio_spec (f g : R) (d e : ℕ) (hg : G.Homogeneous e g) :
    (G.ratio f g d e hg).val * (awayHom f f)^e = (awayHom f g)^d := by
  change fraction f e (g^d) * (awayHom f f)^e = _
  simpa only [map_pow] using fraction_spec f e (g^d)

/-- Ratios multiply exactly on a triple intersection; the two single-chart
ratios have product equal to the ratio for the product of their numerators. -/
theorem ratio_mul (f g t : R) (d e c : ℕ) (hg : G.Homogeneous e g)
    (ht : G.Homogeneous c t) :
    G.ratio f (g*t) d (e+c) (Homogeneous.mul G hg ht) =
      G.ratio f g d e hg * G.ratio f t d c ht := by
  apply Subtype.ext
  change (G.ratio f (g*t) d (e+c) _).val =
    (G.ratio f g d e hg).val * (G.ratio f t d c ht).val
  apply ((survives_unit f).pow (e+c)).isRegular.right
  dsimp only
  rw [G.ratio_spec, map_mul, mul_pow, pow_add, mul_mul_mul_comm, G.ratio_spec, G.ratio_spec]

theorem ratio_self (f : R) (d : ℕ) (hf : G.Homogeneous d f) :
    G.ratio f f d d hf = 1 := by
  apply Subtype.ext
  change (G.ratio f f d d hf).val = 1
  apply ((survives_unit f).pow d).isRegular.right
  dsimp only
  rw [G.ratio_spec, one_mul]

private theorem restrict_ratio_spec (f g : R) (d e : ℕ) (hg : G.Homogeneous e g) :
    (G.chartRestrict f g d e hg (G.ratio f g d e hg)).val * (awayHom (f*g) f)^e =
      (awayHom (f*g) g)^d := by
  have h := congrArg (awayRestrict f g) (G.ratio_spec f g d e hg)
  simpa only [map_mul, map_pow, awayRestrict_base, chartRestrict_val] using h

private theorem ratio_unit (f g : R) (d e : ℕ) (hf : G.Homogeneous d f)
    (hg : G.Homogeneous e g) :
    IsUnit (G.chartRestrict f g d e hg (G.ratio f g d e hg)) := by
  let F := awayHom (f*g) f
  let T := awayHom (f*g) g
  let r := (G.chartRestrict f g d e hg (G.ratio f g d e hg)).val
  have er : r*F^e = T^d := G.restrict_ratio_spec f g d e hg
  let z := fraction (f*g) d (f^(e+d))
  let inv : G.DegreeZeroChart (f*g) (d+e) :=
    ⟨z,d,f^(e+d),by convert Homogeneous.pow G hf (e+d) using 1 <;> ring, fraction_spec _ _ _⟩
  have ez : z * (F*T)^d = F^(e+d) := by
    simpa only [F,T,← map_mul, ← map_pow] using fraction_spec (f*g) d (f^(e+d))
  apply IsUnit.of_mul_eq_one inv
  apply Subtype.ext
  change r*z=1
  apply ((left_unit f g).pow e |>.mul (((left_unit f g).mul (right_unit f g)).pow d)).isRegular.right
  change r*z*(F^e*(F*T)^d) = 1*(F^e*(F*T)^d)
  calc
    _ = (r*F^e) * (z*(F*T)^d) := by ac_rfl
    _ = T^d * F^(e+d) := by rw [er,ez]
    _ = _ := by simp only [one_mul, mul_pow,pow_add,mul_assoc,mul_comm,mul_left_comm]

private theorem clear_denominators {M : Type*} [CommMonoid M] {F T r z A : M} (p e n : ℕ)
    (hr : r*F^e = T^(p+1)) (hz : z*(F*T)^n=A) :
    z*r^n*F^((e+1)*n) = A * T^(p*n) := by
  calc
    _ = (z*F^n)*(r*F^e)^n := by rw [Nat.add_mul,one_mul,pow_add,pow_mul,mul_pow]; ac_rfl
    _ = (z*F^n)*T^(p*n+n) := by rw [hr,← pow_mul,Nat.add_mul,one_mul]
    _ = (z*(F*T)^n)*T^(p*n) := by rw [pow_add,mul_pow]; ac_rfl
    _ = _ := by rw [hz]

/-- The overlap chart D₊(fg) is the principal localization of D₊(f) at
the degree-zero element g^d/f^e. No cancellativity assumptions are needed. -/
def chartRestrict_isLocalization (f g : R) (d e : ℕ) (hd : 0 < d)
    (hf : G.Homogeneous d f) (hg : G.Homogeneous e g) :
    Submonoid.LocalizationMap.AwayMap (G.ratio f g d e hg) (G.DegreeZeroChart (f*g) (d+e)) := by
  let res := G.chartRestrict f g d e hg
  let r := G.ratio f g d e hg
  apply res.toMonoidHom.toLocalizationMap
  · rintro ⟨_,n,rfl⟩
    change IsUnit (res (r^n))
    rw [map_pow]
    exact (G.ratio_unit f g d e hf hg).pow n
  · intro z
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨n,x,hx,hz⟩ := z.property
    let m := (e+1)*n
    let a := x*g^(p*n)
    have ha : G.Homogeneous (m*d) a := by
      have t := Homogeneous.mul G hx (Homogeneous.pow G hg (p*n))
      convert t using 1 <;> dsimp [m] <;> rw [hp, Nat.succ_eq_add_one] <;> ring
    let v : G.DegreeZeroChart f d := ⟨fraction f m a,m,a,ha,fraction_spec _ _ _⟩
    refine ⟨(v,⟨r^n,n,rfl⟩),Subtype.ext ?_⟩
    change z.val * (res (r^n)).val = (res v).val
    rw [map_pow res]
    change z.val * (res r).val^n = awayRestrict f g v.val
    apply ((left_unit f g).pow m).isRegular.right
    have hv : awayRestrict f g v.val * (awayHom (f*g) f)^m = awayHom (f*g) a := by
      have eq := congrArg (awayRestrict f g) (fraction_spec f m a)
      simpa only [map_mul,map_pow,awayRestrict_base] using eq
    dsimp only
    rw [hv]
    change _ = awayHom (f*g) (x*g^(p*n))
    rw [map_mul,map_pow]
    apply clear_denominators p e n
    · calc
        _ = (awayHom (f*g) g)^d := G.restrict_ratio_spec f g d e hg
        _ = _ := congrArg (fun n : ℕ => (awayHom (f*g) g)^n) hp
    · simpa only [← map_mul] using hz
  · intro x y eq
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have he : awayRestrict f g x.val = awayRestrict f g y.val := congrArg Subtype.val eq
    obtain ⟨n,hn⟩ := exists_pow_mul_eq_of_awayRestrict_eq f g he
    refine ⟨⟨r^n,n,rfl⟩,Subtype.ext ?_⟩
    change r.val^n * x.val = r.val^n * y.val
    apply (((survives_unit f).pow e).pow n).isRegular.left
    have h (z : Localization.Away f) :
        ((awayHom f f)^e)^n * (r.val^n*z) = (awayHom f g)^(p*n) * ((awayHom f g)^n*z) := by
      calc
        _ = (r.val * (awayHom f f)^e)^n * z := by rw [mul_pow]; ac_rfl
        _ = ((awayHom f g)^d)^n * z := by rw [G.ratio_spec]
        _ = _ := by rw [← pow_mul,show d*n = p*n+n by simp [hp,Nat.add_mul],pow_add,mul_assoc]
    dsimp only
    rw [h,h,hn]

/-- The localization morphism of the overlap is the ordinary restriction on fractions. -/
@[simp] theorem chartRestrict_isLocalization_apply (f g : R) (d e : ℕ) (hd : 0 < d)
    (hf : G.Homogeneous d f) (hg : G.Homogeneous e g) (x : G.DegreeZeroChart f d) :
    G.chartRestrict_isLocalization f g d e hd hf hg x = G.chartRestrict f g d e hg x := rfl

end
end NagataVerification.MonoidGrading
