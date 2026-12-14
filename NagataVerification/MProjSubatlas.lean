import NagataVerification.Construction2_35MProj

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Restricting MProj to a generating family of homogeneous charts -/

namespace NagataVerification.MonoidGrading

open CategoryTheory PointedMonoidScheme
universe u
variable {R : Type u} [CommMonoidWithZero R] (G : MonoidGrading R)
noncomputable section

/-- Inverting the second term inverts the first whenever the first divides
one of its powers. The homogeneous quotient records the degree as well. -/
def PowerDivides (s t : G.Term) : Prop := ∃ n : ℕ, s ∣ t^n

theorem PowerDivides.of_dvd {s t : G.Term} (h : s ∣ t) : G.PowerDivides s t :=
  ⟨1,by simpa only [pow_one] using h⟩

theorem PowerDivides.refl (s : G.Term) : G.PowerDivides s s := .of_dvd G (dvd_refl s)

theorem PowerDivides.trans {s t v : G.Term} (h : G.PowerDivides s t)
    (h' : G.PowerDivides t v) : G.PowerDivides s v := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  exact ⟨m*n,by rw [pow_mul]; exact hn.trans (pow_dvd_pow_of_dvd hm n)⟩

theorem PowerDivides.mul {s t v : G.Term} (h : G.PowerDivides s v)
    (h' : G.PowerDivides t v) : G.PowerDivides (s*t) v := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  exact ⟨n+m,by rw [pow_add]; exact mul_dvd_mul hn hm⟩

private theorem element_pow (t : G.Term) (n : ℕ) : (t^n).val.1 = t.val.1^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact congrArg (·*t.val.1) ih

private theorem weight_pow (t : G.Term) (n : ℕ) : (t^n).val.2.toAdd = n*t.val.2.toAdd := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact congrArg (·+t.val.2.toAdd) ih

private theorem unit_of_powerDivides {s t : G.Term} (h : G.PowerDivides s t) :
    IsUnit (awayHom t.val.1 s.val.1) := by
  obtain ⟨n,dv⟩ := h
  have elem : s.val.1 ∣ t.val.1^n := (G.element_pow t n) ▸ G.element_dvd dv
  apply isUnit_of_dvd_unit (map_dvd (awayHom t.val.1) elem)
  rw [map_pow]
  have u : IsUnit (awayHom t.val.1 t.val.1) := (Localization.Away.monoidOf t.val.1).map_units
    ⟨t.val.1,Submonoid.mem_powers t.val.1⟩
  exact u.pow n

private def rawRestrict {s t : G.Term} (h : G.PowerDivides s t) :
    Localization.Away s.val.1 →*₀ Localization.Away t.val.1 := by
  apply (Localization.Away.monoidOf s.val.1).lift₀ (awayHom t.val.1)
  rintro ⟨_,n,rfl⟩
  rw [map_pow]
  exact (G.unit_of_powerDivides h).pow n

private theorem rawRestrict_base {s t : G.Term} (h : G.PowerDivides s t) (x : R) :
    G.rawRestrict h (awayHom s.val.1 x) = awayHom t.val.1 x :=
  Submonoid.LocalizationMap.lift_eq (Localization.Away.monoidOf s.val.1)
    (g := (awayHom t.val.1).toMonoidHom) _ x

/-- Restriction on degree-zero coordinates whenever the first homogeneous term
divides a power of the second. This includes finite intersections with a chart
on which all the chosen denominators become units. -/
def chartRefinement {s t : G.Term} (h : G.PowerDivides s t) :
    Term.chart G s →*₀ Term.chart G t where
  toFun z := ⟨G.rawRestrict h z.val, by
    obtain ⟨n,w,hw⟩ := h
    obtain ⟨m,a,ha,hz⟩ := z.property
    have ex : t.val.1^n = s.val.1*w.val.1 :=
      (G.element_pow t n).symm.trans (congrArg (fun v : G.Term => v.val.1) hw)
    have ed : n*t.val.2.toAdd = s.val.2.toAdd+w.val.2.toAdd :=
      (G.weight_pow t n).symm.trans (congrArg (fun v : G.Term => v.val.2.toAdd) hw)
    refine ⟨m*n,a*w.val.1^m,?_,?_⟩
    · have hd := Homogeneous.mul G ha (Homogeneous.pow G w.property m)
      rw [Nat.mul_assoc,ed,Nat.mul_add]
      exact hd
    · have hmap := congrArg (G.rawRestrict (show G.PowerDivides s t from ⟨n,⟨w,hw⟩⟩)) hz
      simp only [map_mul,map_pow,rawRestrict_base] at hmap
      rw [Nat.mul_comm m n,pow_mul, ← map_pow, ex, map_mul, mul_pow, ← mul_assoc, hmap,
        map_mul,map_pow]⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem chartRefinement_id (s : G.Term) :
    G.chartRefinement (PowerDivides.refl G s) = MonoidWithZeroHom.id _ := by
  have eq : G.rawRestrict (PowerDivides.refl G s) = MonoidWithZeroHom.id _ :=
    away_hom_ext (fun x => G.rawRestrict_base _ x)
  exact MonoidWithZeroHom.ext (fun z => Subtype.ext (DFunLike.congr_fun eq z.val))

theorem chartRefinement_comp {s t v : G.Term} (h : G.PowerDivides s t) (h' : G.PowerDivides t v) :
    (G.chartRefinement h').comp (G.chartRefinement h) = G.chartRefinement (PowerDivides.trans G h h') := by
  have eq : (G.rawRestrict h').comp (G.rawRestrict h) = G.rawRestrict (PowerDivides.trans G h h') :=
    away_hom_ext (fun x => by simp only [MonoidWithZeroHom.comp_apply,rawRestrict_base])
  exact MonoidWithZeroHom.ext (fun z => Subtype.ext (DFunLike.congr_fun eq z.val))

theorem chartRefinement_of_dvd {s t : G.Term} (h : s ∣ t) :
    G.chartRefinement (PowerDivides.of_dvd G h) = G.termRestrict h := by
  have eq : G.rawRestrict (PowerDivides.of_dvd G h) = awayDvd (G.element_dvd h) :=
    away_hom_ext (fun x => (G.rawRestrict_base _ x).trans (awayDvd_apply _ x).symm)
  exact MonoidWithZeroHom.ext (fun z => Subtype.ext (DFunLike.congr_fun eq z.val))

/-- The affine scheme morphism induced by a power-divisibility relation. -/
def refineAffine {s t : G.Term} (h : G.PowerDivides s t) :
    affine (Term.chart G t) ⟶ affine (Term.chart G s) := affineMap (G.chartRefinement h)

theorem refineAffine_comp {s t v : G.Term} (h : G.PowerDivides s t) (h' : G.PowerDivides t v) :
    G.refineAffine h' ≫ G.refineAffine h = G.refineAffine (PowerDivides.trans G h h') := by
  apply Subtype.ext
  change PointedMonoidSpectrum.affineSheafedSpaceMap _ ≫ PointedMonoidSpectrum.affineSheafedSpaceMap _ =
    PointedMonoidSpectrum.affineSheafedSpaceMap _
  rw [← PointedMonoidSpectrum.affineSheafedSpaceMap_comp, G.chartRefinement_comp]

theorem refineAffine_id (s : G.Term) : G.refineAffine (PowerDivides.refl G s) = 𝟙 _ := by
  apply Subtype.ext
  change PointedMonoidSpectrum.affineSheafedSpaceMap _ = 𝟙 _
  rw [G.chartRefinement_id,PointedMonoidSpectrum.affineSheafedSpaceMap_id]

variable {I J : Type u} [DecidableEq I] [DecidableEq J]

private theorem product_refines {s : G.Term} (p : I → G.Term) (t : Finset I)
    (h : ∀ i ∈ t, G.PowerDivides (p i) s) : G.PowerDivides (G.product p t) s := by
  induction t using Finset.induction_on with
  | empty =>
    exact PowerDivides.of_dvd G (by simp [product])
  | @insert i t n ih =>
    rw [product, Finset.prod_insert n]
    exact PowerDivides.mul G (h i (Finset.mem_insert_self _ _)) (ih (fun j hj =>
      h j (Finset.mem_insert_of_mem hj)))

variable (p : I → G.Term) (pos : ∀ i, 0 < (p i).val.2.toAdd)

/-- Map from any affine chart into a selected atlas via a chart whose denominator becomes a unit. -/
private def intoFamily {s : G.Term} (i : I) (h : G.PowerDivides (G.product p {i}) s) :
    affine (Term.chart G s) ⟶ (G.diagram p pos).scheme :=
  G.refineAffine h ≫ (G.diagram p pos).chart i

private theorem refine_intoFamily {s t : G.Term} (h : G.PowerDivides s t) (i : I)
    (hi : G.PowerDivides (G.product p {i}) s) :
    G.refineAffine h ≫ G.intoFamily p pos i hi =
      G.intoFamily p pos i (PowerDivides.trans G hi h) := by
  rw [intoFamily,← Category.assoc,G.refineAffine_comp]
  rfl

private theorem intoFamily_eq {s : G.Term} (i j : I)
    (hi : G.PowerDivides (G.product p {i}) s) (hj : G.PowerDivides (G.product p {j}) s) :
    G.intoFamily p pos i hi = G.intoFamily p pos j hj := by
  let D := G.diagram p pos
  have pair : G.PowerDivides (G.product p {i,j}) s := by
    apply G.product_refines
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | h
    · simpa only [product,Finset.prod_singleton] using hi
    · have eq := Finset.mem_singleton.mp h
      subst l
      simpa only [product,Finset.prod_singleton] using hj
  have comp (l : I) (hl : l ∈ ({i,j} : Finset I)) :
      G.refineAffine pair ≫ affineMap (D.res (Finset.singleton_subset_iff.mpr hl)) =
        G.refineAffine (PowerDivides.trans G (PowerDivides.of_dvd G
          (G.product_dvd p (Finset.singleton_subset_iff.mpr hl))) pair) := by
    change G.refineAffine pair ≫ affineMap (G.termRestrict
      (G.product_dvd p (Finset.singleton_subset_iff.mpr hl))) = _
    rw [← G.chartRefinement_of_dvd]
    exact G.refineAffine_comp _ _
  let li : i ∈ ({i,j} : Finset I) := Finset.mem_insert_self _ _
  let lj : j ∈ ({i,j} : Finset I) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  calc
    _ = G.refineAffine pair ≫ D.overlapLeft i j ≫ D.chart i := by
      rw [← Category.assoc]
      change _ = (G.refineAffine pair ≫ affineMap (D.res (Finset.singleton_subset_iff.mpr li))) ≫ _
      rw [comp i li]
      rfl
    _ = G.refineAffine pair ≫ D.overlapRight i j ≫ D.chart j :=
      congrArg (G.refineAffine pair ≫ ·) (D.overlapSquare i j).w
    _ = _ := by
      rw [← Category.assoc]
      change (G.refineAffine pair ≫ affineMap (D.res (Finset.singleton_subset_iff.mpr lj))) ≫ _ = _
      rw [comp j lj]
      rfl

variable (q : J → G.Term) (qpos : ∀ j, 0 < (q j).val.2.toAdd)

/-- Every chart of the first family is contained in a chart of the second family. -/
def RefinesFamily : Prop := ∀ i, ∃ j, G.PowerDivides (q j) (p i)

private theorem singleton_refines {i : I} {j : J} (h : G.PowerDivides (q j) (p i)) :
    G.PowerDivides (G.product q {j}) (G.product p {i}) := by
  simpa only [product,Finset.prod_singleton] using h

private theorem exists_refinement_map (cover : G.RefinesFamily p q) :
    ∃ m : (G.diagram p pos).scheme ⟶ (G.diagram q qpos).scheme,
      ∀ i j (h : G.PowerDivides (q j) (p i)),
        (G.diagram p pos).chart i ≫ m = G.intoFamily q qpos j (G.singleton_refines p q h) := by
  let D := G.diagram p pos
  let sel i := (cover i).choose
  have hit i : G.PowerDivides (G.product q {sel i}) (G.product p {i}) :=
    G.singleton_refines p q (cover i).choose_spec
  let a i := G.intoFamily q qpos (sel i) (hit i)
  obtain ⟨m,hm,_⟩ := existsUnique_openCover_desc D.chart D.covers a (by
    intro i j
    let sq := D.overlapSquare i j
    obtain ⟨u,ul,ur⟩ := sq.exists_lift _ _ (openBaseChange_isPullback (D.chart i) (D.chart j)).w
    rw [← ul, ← ur, Category.assoc,Category.assoc]
    apply congrArg (u ≫ ·)
    let li : ({i} : Finset I) ⊆ {i,j} := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    let lj : ({j} : Finset I) ⊆ {i,j} := Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    change affineMap (G.termRestrict (G.product_dvd p li)) ≫ G.intoFamily q qpos (sel i) (hit i) =
      affineMap (G.termRestrict (G.product_dvd p lj)) ≫ G.intoFamily q qpos (sel j) (hit j)
    rw [← G.chartRefinement_of_dvd,← G.chartRefinement_of_dvd]
    change G.refineAffine (PowerDivides.of_dvd G (G.product_dvd p li)) ≫ _ =
      G.refineAffine (PowerDivides.of_dvd G (G.product_dvd p lj)) ≫ _
    rw [G.refine_intoFamily,G.refine_intoFamily]
    apply G.intoFamily_eq)
  refine ⟨m,fun i j h => (hm i).trans ?_⟩
  exact G.intoFamily_eq q qpos _ _ _ _

/-- Comparison of the glued schemes for mutually cofinal families of homogeneous charts. -/
def familyIso (forward : G.RefinesFamily p q) (backward : G.RefinesFamily q p) :
    (G.diagram p pos).scheme ≅ (G.diagram q qpos).scheme := by
  let m := (G.exists_refinement_map p pos q qpos forward).choose
  let n := (G.exists_refinement_map q qpos p pos backward).choose
  have hm := (G.exists_refinement_map p pos q qpos forward).choose_spec
  have hn := (G.exists_refinement_map q qpos p pos backward).choose_spec
  have factor {A B : Type u} [DecidableEq A] [DecidableEq B] (pa : A → G.Term) (pb : B → G.Term)
      (posa : ∀ i,0<(pa i).val.2.toAdd) (posb : ∀ j,0<(pb j).val.2.toAdd)
      (m' : (G.diagram pa posa).scheme ⟶ (G.diagram pb posb).scheme)
      (n' : (G.diagram pb posb).scheme ⟶ (G.diagram pa posa).scheme)
      (cov : G.RefinesFamily pa pb) (rev : G.RefinesFamily pb pa)
      (fits : ∀ i j (h : G.PowerDivides (pb j) (pa i)), (G.diagram pa posa).chart i ≫ m' =
        G.intoFamily pb posb j (G.singleton_refines pa pb h))
      (fits' : ∀ j i (h : G.PowerDivides (pa i) (pb j)), (G.diagram pb posb).chart j ≫ n' =
        G.intoFamily pa posa i (G.singleton_refines pb pa h)) : m' ≫ n' = 𝟙 _ := by
    apply hom_ext_openCover (G.diagram pa posa).chart (G.diagram pa posa).covers
    intro i
    obtain ⟨j,hj⟩ := cov i
    obtain ⟨l,hl⟩ := rev j
    rw [← Category.assoc, fits i j hj, intoFamily, Category.assoc,fits' j l hl,
      G.refine_intoFamily,Category.comp_id]
    have eq := G.intoFamily_eq pa posa l i
      (PowerDivides.trans G (G.singleton_refines pb pa hl) (G.singleton_refines pa pb hj))
      (PowerDivides.refl G (G.product pa {i}))
    simpa only [intoFamily,refineAffine_id,Category.id_comp] using eq
  exact ⟨m,n,factor p q pos qpos m n forward backward hm hn,
    factor q p qpos pos n m backward forward hn hm⟩

/-- The morphism from a chosen chart family to the degree-zero coefficient
chart. This uses the same affine base for every family of denominators. -/
def familyBase : (G.diagram p pos).scheme ⟶ affine (Term.chart G (1 : G.Term)) :=
  (G.diagram p pos).toBase ≫ G.refineAffine (PowerDivides.of_dvd G (one_dvd (G.product p ∅)))

theorem chart_familyBase (i : I) :
    (G.diagram p pos).chart i ≫ G.familyBase p pos =
      G.refineAffine (PowerDivides.of_dvd G (one_dvd (G.product p {i}))) := by
  rw [familyBase,← Category.assoc,HomogeneousChartDiagram.chart_toBase]
  change affineMap (G.termRestrict (G.product_dvd p (Finset.empty_subset ({i} : Finset I)))) ≫ _ = _
  rw [← G.chartRefinement_of_dvd]
  exact G.refineAffine_comp _ _

theorem familyIso_base (forward : G.RefinesFamily p q) (backward : G.RefinesFamily q p) :
    (G.familyIso p pos q qpos forward backward).hom ≫ G.familyBase q qpos = G.familyBase p pos := by
  apply hom_ext_openCover (G.diagram p pos).chart (G.diagram p pos).covers
  intro i
  obtain ⟨j,h⟩ := forward i
  have eq := (G.exists_refinement_map p pos q qpos forward).choose_spec i j h
  change (G.diagram p pos).chart i ≫ (G.familyIso p pos q qpos forward backward).hom =
    G.intoFamily q qpos j _ at eq
  rw [← Category.assoc,eq,intoFamily,Category.assoc,G.chart_familyBase,G.chart_familyBase,
    G.refineAffine_comp]

private theorem powerDivides_zero {s t : G.Term} (h0 : t.val.1 = 0) (ht : 0 < t.val.2.toAdd) :
    G.PowerDivides s t := by
  let n := s.val.2.toAdd+1
  let k := n*t.val.2.toAdd-s.val.2.toAdd
  let w : G.Term := ⟨(0,Multiplicative.ofAdd k),G.homogeneous_zero k⟩
  refine ⟨n,w,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (t^n).val.1 = s.val.1*0
    rw [G.element_pow,h0,zero_pow (Nat.succ_ne_zero _),mul_zero]
  · apply Multiplicative.toAdd.injective
    change (t^n).val.2.toAdd = s.val.2.toAdd+k
    rw [G.weight_pow]
    have hn : s.val.2.toAdd ≤ n*t.val.2.toAdd :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_right n ht)
    exact (Nat.add_sub_of_le hn).symm

private theorem empty_chart_of_zero {t : G.Term} (h0 : t.val.1 = 0) :
    IsEmpty (affine (Term.chart G t)).toSheafedSpace := by
  have ht : IsUnit (awayHom t.val.1 t.val.1) :=
    (Localization.Away.monoidOf t.val.1).map_units ⟨t.val.1,Submonoid.mem_powers _⟩
  have hz : awayHom t.val.1 t.val.1 = 0 := (congrArg (awayHom t.val.1) h0).trans (map_zero _)
  rw [hz] at ht
  obtain ⟨w,hw⟩ := ht
  have h : (0 : Localization.Away t.val.1) = 1 := by
    have z := w.mul_inv
    rw [hw, zero_mul] at z
    exact z
  have h' : (0 : Term.chart G t) = 1 := Subtype.ext h
  exact ⟨fun x => x.one_notMem (h' ▸ x.zero_mem)⟩

private theorem unique_map_from_empty (X Y : PointedMonoidScheme.{u}) (hx : IsEmpty X.toSheafedSpace) :
    ∃! m : X ⟶ Y, True := by
  let j : (_i : PEmpty.{u+1}) → X ⟶ X := fun _ => 𝟙 X
  let hj : ∀ i : PEmpty.{u+1}, AlgebraicGeometry.SheafedSpace.IsOpenImmersion (j i).val :=
    fun i => nomatch i
  have cover (x : X.toSheafedSpace) : ∃ i, x ∈ Set.range (j i).val.hom.base := (hx.false x).elim
  let g : (_i : PEmpty.{u+1}) → X ⟶ Y := fun i => PEmpty.elim i
  obtain ⟨m,_,unique⟩ := @PointedMonoidScheme.existsUnique_openCover_desc X Y PEmpty.{u+1}
    (fun _ => X) j hj cover g (fun i _ => PEmpty.elim i)
  exact ⟨m,trivial,fun n _ => unique n (fun i => PEmpty.elim i)⟩

/-- The canonical map from a selected family into the all-chart spectrum. -/
def familyInclusion : (G.diagram p pos).scheme ⟶ G.mProj := by
  classical
  let q : G.Positive → G.Term := Subtype.val
  let cover : G.RefinesFamily p q := fun i => ⟨⟨p i,pos i⟩,PowerDivides.refl G _⟩
  exact (G.exists_refinement_map p pos q Subtype.property cover).choose

private theorem isIso_familyInclusion (cover : ∀ t : G.Positive, t.val.val.1 ≠ 0 → ∃ i, p i ∣ t.val) :
    IsIso (G.familyInclusion p pos) := by
  classical
  let q : G.Positive → G.Term := Subtype.val
  let qpos : ∀ t, 0 < (q t).val.2.toAdd := Subtype.property
  have forward : G.RefinesFamily p q := fun i => ⟨⟨p i,pos i⟩,PowerDivides.refl G _⟩
  by_cases h : Nonempty I
  ·
    have back : G.RefinesFamily q p := by
      intro t
      by_cases h0 : t.val.val.1=0
      · exact ⟨h.some,G.powerDivides_zero h0 t.property⟩
      · obtain ⟨i,hi⟩ := cover t h0
        exact ⟨i,PowerDivides.of_dvd G hi⟩
    exact (G.familyIso p pos q qpos forward back).isIso_hom
  · have h : IsEmpty I := not_nonempty_iff.mp h
    have emptyX : IsEmpty (G.diagram p pos).scheme.toSheafedSpace := ⟨fun x => by
      obtain ⟨i,_⟩ := (G.diagram p pos).covers x
      exact h.false i⟩
    have emptyY : IsEmpty G.mProj.toSheafedSpace := ⟨fun y => by
      obtain ⟨t,c,_⟩ := G.standardDiagram.covers y
      have h0 : t.val.val.1=0 := by
        by_contra hn
        obtain ⟨i,_⟩ := cover t hn
        exact h.false i
      have z : (G.product q {t}).val.1 = 0 := by
        simpa only [product,Finset.prod_singleton,q] using h0
      exact (G.empty_chart_of_zero z).false c⟩
    let n := unique_map_from_empty G.mProj (G.diagram p pos).scheme emptyY
    exact ⟨n.choose,
      (unique_map_from_empty _ _ emptyX).unique trivial trivial,
      (unique_map_from_empty _ _ emptyY).unique trivial trivial⟩

/-- Selecting denominators which divide all nonzero positive homogeneous
terms gives the full projective spectrum, including for an empty family. -/
def mProjIsoOfGenerators (cover : ∀ t : G.Positive, t.val.val.1 ≠ 0 → ∃ i, p i ∣ t.val) :
    (G.diagram p pos).scheme ≅ G.mProj := by
  letI := G.isIso_familyInclusion p pos cover
  exact asIso (G.familyInclusion p pos)

@[simp] theorem mProjIsoOfGenerators_hom
    (cover : ∀ t : G.Positive, t.val.val.1 ≠ 0 → ∃ i, p i ∣ t.val) :
    (G.mProjIsoOfGenerators p pos cover).hom = G.familyInclusion p pos := rfl

/-- The actual affine chart of a generator inside the selected scheme. -/
def selectedChart (i : I) : affine (Term.chart G (p i)) ⟶ (G.diagram p pos).scheme :=
  (G.termEqIso (s := G.product p {i}) (t := p i) (by simp [product])).hom ≫
    (G.diagram p pos).chart i

/-- The atlas comparison identifies the affine inclusion for each individual generator. -/
theorem selectedChart_familyInclusion (i : I) :
    G.selectedChart p pos i ≫ G.familyInclusion p pos = G.standardChart ⟨p i,pos i⟩ := by
  classical
  let q : G.Positive → G.Term := Subtype.val
  let t : G.Positive := ⟨p i,pos i⟩
  let cov : G.RefinesFamily p q := fun j => ⟨⟨p j,pos j⟩,PowerDivides.refl G _⟩
  have eq := (G.exists_refinement_map p pos q Subtype.property cov).choose_spec i t (PowerDivides.refl G _)
  change (G.diagram p pos).chart i ≫ G.familyInclusion p pos =
    G.refineAffine _ ≫ G.standardDiagram.chart t at eq
  rw [selectedChart,Category.assoc,eq,← Category.assoc]
  have left : G.product p {i} = p i := by simp [product]
  have right : G.product q {t} = p i := by simp [product,q,t]
  change (affineMap (G.termRestrict (dvd_of_eq left)) ≫ G.refineAffine _) ≫ _ =
    affineMap (G.termRestrict (dvd_of_eq right)) ≫ _
  rw [← G.chartRefinement_of_dvd]
  exact congrArg (· ≫ G.standardDiagram.chart t)
    (G.refineAffine_comp (G.singleton_refines p q (i := i) (j := t) (PowerDivides.refl G _))
      (PowerDivides.of_dvd G (dvd_of_eq left)))

theorem mProjIsoOfGenerators_chart (cover : ∀ t : G.Positive, t.val.val.1 ≠ 0 → ∃ i, p i ∣ t.val)
    (i : I) : G.selectedChart p pos i ≫ (G.mProjIsoOfGenerators p pos cover).hom =
      G.standardChart ⟨p i,pos i⟩ := G.selectedChart_familyInclusion p pos i

private theorem refineAffine_eqToHom {s t : G.Term} (h : s=t) :
    G.refineAffine (PowerDivides.of_dvd G (dvd_of_eq h)) =
      eqToHom (congrArg (fun v : G.Term => affine (Term.chart G v)) h.symm) := by
  subst t
  exact G.refineAffine_id s

/-- Every selected atlas maps over the original degree-zero coefficient monoid. -/
theorem familyInclusion_toBase : G.familyInclusion p pos ≫ G.mProjToBase =
    G.familyBase p pos ≫ affineMap G.zeroPartMap := by
  classical
  let q : G.Positive → G.Term := Subtype.val
  let qpos : ∀ i,0<(q i).val.2.toAdd := Subtype.property
  let cov : G.RefinesFamily p q := fun i => ⟨⟨p i,pos i⟩,PowerDivides.refl G _⟩
  have total : G.familyBase q qpos ≫ affineMap G.zeroPartMap = G.mProjToBase := by
    let h : (1 : G.Term) = G.product q ∅ := by simp [product]
    change (G.standardDiagram.toBase ≫ G.refineAffine (PowerDivides.of_dvd G (dvd_of_eq h))) ≫
      affineMap G.zeroPartMap = _
    rw [Category.assoc,G.refineAffine_eqToHom h]
    rfl
  have eq : G.familyInclusion p pos ≫ G.familyBase q qpos = G.familyBase p pos := by
    apply hom_ext_openCover (G.diagram p pos).chart (G.diagram p pos).covers
    intro i
    let t : G.Positive := ⟨p i,pos i⟩
    have h := (G.exists_refinement_map p pos q qpos cov).choose_spec i t (PowerDivides.refl G _)
    change (G.diagram p pos).chart i ≫ G.familyInclusion p pos = G.intoFamily q qpos t _ at h
    rw [← Category.assoc,h,intoFamily,Category.assoc,G.chart_familyBase,G.chart_familyBase,
      G.refineAffine_comp]
  rw [← total,← Category.assoc,eq]

theorem mProjIsoOfGenerators_toBase
    (cover : ∀ t : G.Positive, t.val.val.1 ≠ 0 → ∃ i, p i ∣ t.val) :
    (G.mProjIsoOfGenerators p pos cover).hom ≫ G.mProjToBase =
      G.familyBase p pos ≫ affineMap G.zeroPartMap := G.familyInclusion_toBase p pos

end
end NagataVerification.MonoidGrading
