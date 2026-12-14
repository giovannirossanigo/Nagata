import NagataVerification.Construction2_35
import NagataVerification.GradedQuotient

set_option linter.style.header false

/-! # Total degree and the homogeneous charts of a polynomial pointed monoid -/

namespace NagataVerification.HomogeneousPolynomial

universe u
variable (A ι : Type u) [CommMonoidWithZero A]

private abbrev scalar (M : Type u) [CommMonoidWithZero M] : PointedCommMonCat.fieldOne.{u} →*₀ M :=
  PointedCommMonCat.fieldOneIsInitial.to (.of M)

private abbrev presentation := pointedPushoutCongruence (scalar A) (scalar (FreePointedMonoid ι))
private abbrev raw := A × FreePointedMonoid ι
private abbrev quotientMap : raw A ι →*₀ PolynomialPointedMonoid A ι :=
  congruenceQuotientMap (presentation A ι)

private def collapsed (p : raw A ι) : Prop := p.1 = 0 ∨ p.2 = 0

private theorem collapsed_mul_left (p q : raw A ι) (h : collapsed A ι p) : collapsed A ι (p*q) := by
  rcases h with h | h
  · exact Or.inl (by change p.1*q.1 = 0; rw [h,zero_mul])
  · exact Or.inr (by change p.2*q.2 = 0; rw [h,zero_mul])

/-- In the coefficient/monomial presentation, all pairs with a zero coordinate
represent zero and all other pairs retain both coordinates. -/
private def normalCongruence : Con (raw A ι) where
  r x y := x = y ∨ collapsed A ι x ∧ collapsed A ι y
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr h.symm)
    trans := by
      rintro x y z (rfl | ⟨hx,hy⟩) (rfl | ⟨hy',hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy',hz⟩
      · exact Or.inr ⟨hx,hy⟩
      · exact Or.inr ⟨hx,hz⟩ }
  mul' := by
    rintro x y p q (rfl | ⟨hx,hy⟩) h
    · rcases h with rfl | ⟨hp,hq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨mul_comm x p ▸ collapsed_mul_left A ι p x hp,
          mul_comm x q ▸ collapsed_mul_left A ι q x hq⟩
    · exact Or.inr ⟨collapsed_mul_left A ι x p hx,collapsed_mul_left A ι y q hy⟩

private theorem presentation_le_normal : presentation A ι ≤ normalCongruence A ι := by
  apply Con.conGen_le.mpr
  rintro _ _ ⟨a,rfl,rfl⟩
  cases a with
  | none => exact Or.inr ⟨Or.inl (map_zero _),Or.inr (map_zero _)⟩
  | some a =>
    have e : a = 1 := Subsingleton.elim _ _
    subst a
    exact Or.inl (by change (scalar A 1,1) = (1,scalar (FreePointedMonoid ι) 1); simp)

private noncomputable def rawDegree (p : raw A ι) : ℕ := by
  classical
  exact if p.1 = 0 then 0 else match p.2 with
    | none => 0
    | some m => m.toAdd.card

private theorem rawDegree_collapsed {p : raw A ι} (h : collapsed A ι p) : rawDegree A ι p = 0 := by
  classical
  rcases h with h | h
  · simp [rawDegree,h]
  · simp [rawDegree,h]

/-- The ordinary total degree, set to zero on the absorbing zero element. -/
noncomputable def totalDegree : PolynomialPointedMonoid A ι → ℕ :=
  Quotient.lift (rawDegree A ι) (fun p q h => by
    rcases presentation_le_normal A ι h with rfl | ⟨hp,hq⟩
    · rfl
    · exact (rawDegree_collapsed A ι hp).trans (rawDegree_collapsed A ι hq).symm)

private theorem nonzero_pair (p : raw A ι) (hp : quotientMap A ι p ≠ 0) :
    p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  rw [← pointedPushout_pure (scalar A) (scalar (FreePointedMonoid ι)) p.1 p.2] at hp
  exact ⟨fun h => hp (by rw [h,map_zero,zero_mul]),fun h => hp (by rw [h,map_zero,mul_zero])⟩

private theorem totalDegree_mul (x y : PolynomialPointedMonoid A ι) (h : x*y ≠ 0) :
    totalDegree A ι (x*y) = totalDegree A ι x + totalDegree A ι y := by
  classical
  obtain ⟨⟨a,m⟩,rfl⟩ := congruenceQuotientMap_surjective (presentation A ι) x
  obtain ⟨⟨b,n⟩,rfl⟩ := congruenceQuotientMap_surjective (presentation A ι) y
  have hq : quotientMap A ι (a*b,m*n) ≠ 0 := by
    change quotientMap A ι ((a,m)*(b,n)) ≠ 0
    rwa [map_mul]
  obtain ⟨hab,hmn⟩ := nonzero_pair A ι _ hq
  change a*b ≠ 0 at hab
  change m*n ≠ 0 at hmn
  have hm := left_ne_zero_of_mul hmn
  have hn := right_ne_zero_of_mul hmn
  cases m with
  | none => exact (hm rfl).elim
  | some m =>
    cases n with
    | none => exact (hn rfl).elim
    | some n =>
      change rawDegree A ι (a*b,(↑(m*n) : FreePointedMonoid ι)) =
        rawDegree A ι (a,(↑m : FreePointedMonoid ι)) + rawDegree A ι (b,(↑n : FreePointedMonoid ι))
      simp only [rawDegree,ite_eq_right hab,ite_eq_right (left_ne_zero_of_mul hab),
        ite_eq_right (right_ne_zero_of_mul hab)]
      rw [toAdd_mul,Multiset.card_add]

/-- The genuine natural grading of the polynomial monoid, including coefficients
with zero divisors. -/
noncomputable def grading : MonoidGrading (PolynomialPointedMonoid A ι) where
  degree p := totalDegree A ι p.val
  degree_one _ := by
    classical
    change rawDegree A ι (1,1) = 0
    by_cases h : (1:A)=0 <;> (simp [rawDegree,h] <;> rfl)
  degree_mul x y := totalDegree_mul A ι x y

theorem homogeneous_coefficient (a : A) :
    (grading A ι).Homogeneous 0 (PolynomialPointedMonoid.coefficient A ι a) := by
  classical
  intro hn
  have ha : a ≠ 0 := fun e => hn (e ▸ map_zero _)
  change rawDegree A ι (a,1) = 0
  simp [rawDegree,ha]
  rfl

theorem homogeneous_var (i : ι) :
    (grading A ι).Homogeneous 1 (PolynomialPointedMonoid.var A i) := by
  classical
  intro hn
  have ha : (1:A) ≠ 0 := (nonzero_pair A ι (1,FreePointedMonoid.var i) hn).1
  change rawDegree A ι (1,FreePointedMonoid.var i) = 1
  simp [rawDegree,ha,FreePointedMonoid.var]

theorem homogeneous_word (a : A) (w : List ι) :
    (grading A ι).Homogeneous w.length (PolynomialPointedMonoid.coefficient A ι a *
      (w.map (PolynomialPointedMonoid.var A)).prod) := by
  have h : (grading A ι).Homogeneous w.length (w.map (PolynomialPointedMonoid.var A)).prod := by
    induction w with
    | nil => exact (grading A ι).homogeneous_one
    | cons j w ih =>
      simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.add_comm 1] using
        MonoidGrading.Homogeneous.mul (grading A ι) (homogeneous_var A ι j) ih
  simpa only [zero_add] using MonoidGrading.Homogeneous.mul (grading A ι) (homogeneous_coefficient A ι a) h

private theorem freeWord (w : List ι) :
    (w.map FreePointedMonoid.var).prod = (↑(Multiplicative.ofAdd (w : Multiset ι)) : FreePointedMonoid ι) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.map_cons,List.prod_cons,ih]; rfl

private theorem word_repr (a : A) (w : List ι) :
    PolynomialPointedMonoid.coefficient A ι a * (w.map (PolynomialPointedMonoid.var A)).prod =
      quotientMap A ι (a,↑(Multiplicative.ofAdd (w : Multiset ι))) := by
  let p := pointedPushoutInr (scalar A) (scalar (FreePointedMonoid ι))
  have eq := congrArg p (freeWord ι w)
  rw [map_list_prod,List.map_map] at eq
  change (w.map (PolynomialPointedMonoid.var A)).prod = p _ at eq
  rw [eq]
  exact pointedPushout_pure _ _ _ _

/-- Each nonzero polynomial has a monomial expression, and its word length
agrees with its homogeneous degree. -/
theorem exists_word_of_homogeneous {n : ℕ} {x : PolynomialPointedMonoid A ι}
    (h : (grading A ι).Homogeneous n x) (hn : x ≠ 0) :
    ∃ (a : A) (w : List ι), w.length = n ∧
      PolynomialPointedMonoid.coefficient A ι a * (w.map (PolynomialPointedMonoid.var A)).prod = x := by
  obtain ⟨⟨a,m⟩,rfl⟩ := congruenceQuotientMap_surjective (presentation A ι) x
  obtain ⟨_,hm⟩ := nonzero_pair A ι (a,m) hn
  cases m with
  | none => exact (hm rfl).elim
  | some m =>
    let w := m.toAdd.toList
    have hw : (w : Multiset ι) = m.toAdd := m.toAdd.coe_toList
    have eq : PolynomialPointedMonoid.coefficient A ι a * (w.map (PolynomialPointedMonoid.var A)).prod =
        quotientMap A ι (a,↑m) := by rw [word_repr,hw]; rfl
    have eh := homogeneous_word A ι a w
    rw [eq] at eh
    exact ⟨a,w,(eh hn).symm.trans (h hn),eq⟩

/-- Agreement between the polynomial degree-zero condition and the general
graded-monoid definition at every standard variable. -/
theorem isDegreeZero_iff_mem_gradedChart (i : ι)
    (z : Localization.Away (PolynomialPointedMonoid.var A i)) :
    IsDegreeZero A ι i z ↔ z ∈ (grading A ι).degreeZeroChart (PolynomialPointedMonoid.var A i) 1 := by
  constructor
  · rintro ⟨a,w,h⟩
    exact ⟨w.length,_,by simpa only [Nat.mul_one] using homogeneous_word A ι a w,h⟩
  · rintro ⟨n,x,hx,eq⟩
    by_cases h : x = 0
    · subst x
      have hu := ((localization A ι i).map_units ⟨_,Submonoid.mem_powers _⟩).pow n
      have ez : z = 0 := by
        apply hu.isRegular.right
        change z * (toLocalization A ι i (PolynomialPointedMonoid.var A i))^n =
          0 * (toLocalization A ι i (PolynomialPointedMonoid.var A i))^n
        exact eq.trans ((map_zero _).trans (zero_mul _).symm)
      exact ⟨0,[],by simp [ez]⟩
    · obtain ⟨a,w,hw,e⟩ := exists_word_of_homogeneous A ι (by simpa only [Nat.mul_one] using hx) h
      exact ⟨a,w,by rw [hw,e]; exact eq⟩

/-- The chart coordinate presentation is isomorphic to the actual homogeneous
part of the localization in the general grading formalism. -/
noncomputable def toGradedChart (i : ι) : Chart A ι i →*₀
    (grading A ι).DegreeZeroChart (PolynomialPointedMonoid.var A i) 1 where
  toFun x := ⟨inclusion A ι i x, (isDegreeZero_iff_mem_gradedChart A ι i _).mp
    ((mem_range_iff_degreeZero A ι i _).mp ⟨x,rfl⟩)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)

theorem toGradedChart_bijective (i : ι) : Function.Bijective (toGradedChart A ι i) := by
  refine ⟨fun _ _ e => inclusion_injective A ι i (congrArg Subtype.val e),?_⟩
  intro z
  obtain ⟨x,hx⟩ := (mem_range_iff_degreeZero A ι i z.val).mpr
    ((isDegreeZero_iff_mem_gradedChart A ι i z.val).mpr z.property)
  exact ⟨x,Subtype.ext hx⟩

private theorem image_word_homogeneous {R : Type u} [CommMonoidWithZero R] (H : MonoidGrading R)
    (q : PolynomialPointedMonoid A ι →*₀ R)
    (hc : ∀ a, H.Homogeneous 0 (q (PolynomialPointedMonoid.coefficient A ι a)))
    (hv : ∀ i, H.Homogeneous 1 (q (PolynomialPointedMonoid.var A i)))
    (a : A) (w : List ι) : H.Homogeneous w.length
      (q (PolynomialPointedMonoid.coefficient A ι a * (w.map (PolynomialPointedMonoid.var A)).prod)) := by
  have h : H.Homogeneous w.length (q ((w.map (PolynomialPointedMonoid.var A)).prod)) := by
    induction w with
    | nil => simpa using H.homogeneous_one
    | cons j w ih =>
      simpa only [List.map_cons,List.prod_cons,List.length_cons,map_mul,Nat.add_comm 1] using
        MonoidGrading.Homogeneous.mul H (hv j) ih
  simpa only [zero_add,map_mul] using MonoidGrading.Homogeneous.mul H (hc a) h

/-- A polynomial homomorphism is graded as soon as it sends coefficients to
degree zero and the variables to degree one. -/
theorem preservesDegree_of_generators {R : Type u} [CommMonoidWithZero R] (H : MonoidGrading R)
    (q : PolynomialPointedMonoid A ι →*₀ R)
    (hc : ∀ a, H.Homogeneous 0 (q (PolynomialPointedMonoid.coefficient A ι a)))
    (hv : ∀ i, H.Homogeneous 1 (q (PolynomialPointedMonoid.var A i))) :
    (grading A ι).PreservesDegree H q := by
  rintro n x hx
  by_cases h : x = 0
  · simpa only [h,map_zero] using H.homogeneous_zero n
  obtain ⟨a,w,hw,rfl⟩ := exists_word_of_homogeneous A ι hx h
  exact hw ▸ image_word_homogeneous A ι H q hc hv a w

/-- On each standard polynomial chart the map of a graded quotient is the
surjective restriction to degree zero of the localized homomorphism. -/
theorem polynomialQuotient_chart_surjective {R : Type u} [CommMonoidWithZero R] (H : MonoidGrading R)
    (q : PolynomialPointedMonoid A ι →*₀ R) (graded : (grading A ι).PreservesDegree H q)
    (surj : Function.Surjective q) (i : ι) :
    Function.Surjective (((grading A ι).degreeZeroMap H q graded (PolynomialPointedMonoid.var A i) 1).comp
      (toGradedChart A ι i)) :=
  ((grading A ι).degreeZeroMap_surjective H q graded surj _ _).comp (toGradedChart_bijective A ι i).2

end NagataVerification.HomogeneousPolynomial
