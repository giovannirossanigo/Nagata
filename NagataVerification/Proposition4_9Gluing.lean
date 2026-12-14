import NagataVerification.Construction2_30Gluing
import NagataVerification.ProperGraph
import NagataVerification.Remark2_32

set_option linter.style.header false

/-! # Proposition 4.9 — gluing open chart lifts of the strict transform -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {U X Y Z A P : PointedMonoidScheme.{u}}

/-- Morphisms over a base into a separated target are determined on a
schematically dominant source. -/
theorem InjectiveOnSections.hom_ext_of_separated {j : U ⟶ Z}
    (dense : InjectiveOnSections j) {f : X ⟶ Y} (sep : IsSeparated f)
    {a b : Z ⟶ X} (over : a ≫ f = b ≫ f) (agree : j ≫ a = j ≫ b) : a = b := by
  obtain ⟨_, hd⟩ := sep
  let pair := pullback.lift a b over
  have eq : (j ≫ a) ≫ pullback.diagonal f = j ≫ pair := by
    apply pullback.hom_ext <;>
      simp only [pair, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
        pullback.lift_fst, pullback.lift_snd, Category.comp_id, agree]
  obtain ⟨l, hl, _⟩ := dense.factor_closed pair (pullback.diagonal f) hd (j ≫ a) eq
  have fst := congrArg (· ≫ pullback.fst f f) hl
  have snd := congrArg (· ≫ pullback.snd f f) hl
  simp only [pair, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
    pullback.lift_fst, pullback.lift_snd, Category.comp_id] at fst snd
  exact fst.symm.trans snd

/-- Two lifts from an open of the base coincide if the morphism is separated
and an isomorphism above a schematically dense open of that base. -/
theorem hom_ext_open_of_dense_iso {f : X ⟶ Y} (sep : IsSeparated f)
    {o : U ⟶ Y} {s : U ⟶ X} (sq : IsPullback s (𝟙 U) f o)
    (dense : InjectiveOnSections o) (t : Z ⟶ Y) [SheafedSpace.IsOpenImmersion t.val]
    {a b : Z ⟶ X} (ha : a ≫ f = t) (hb : b ≫ f = t) : a = b := by
  let left := openBaseChangeFst o t
  let right := openBaseChangeSnd o t
  have outer := openBaseChange_isPullback o t
  apply (dense.restrict_open outer).hom_ext_of_separated sep (ha.trans hb.symm)
  have unique (l : Z ⟶ X) (hl : l ≫ f = t) : right ≫ l = left ≫ s := by
    have comm : (right ≫ l) ≫ f = left ≫ o := by rw [Category.assoc, hl]; exact outer.w.symm
    obtain ⟨m, h1, h2⟩ := sq.exists_lift _ _ comm
    rw [Category.comp_id] at h2
    exact h2 ▸ h1.symm
  exact (unique a ha).trans (unique b hb).symm

/-- The local inverse maps on an open cover of the source glue when the
map is separated and an isomorphism above a schematically dense base open. -/
theorem isOpenImmersion_of_dense_iso_and_open_charts {f : X ⟶ Y} (sep : IsSeparated f)
    {o : U ⟶ Y} {s : U ⟶ X} (sq : IsPullback s (𝟙 U) f o)
    (dense : InjectiveOnSections o) {ι : Type u} {V : ι → PointedMonoidScheme.{u}}
    (j : ∀ i, V i ⟶ X) [hj : ∀ i, SheafedSpace.IsOpenImmersion (j i).val]
    (cover : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (j i).val.hom.base)
    (hopen : ∀ i, SheafedSpace.IsOpenImmersion (j i ≫ f).val) : IsOpenImmersion f := by
  let w := fun i => j i ≫ f
  have hw (i : ι) : SheafedSpace.IsOpenImmersion (w i).val := hopen i
  let R : Opens Y.toSheafedSpace := ⨆ i,
    ⟨Set.range (w i).val.hom.base, (hw i).base_open.isOpen_range⟩
  let r := Y.ofRestrict R
  have hr : Set.range r.val.hom.base = (R : Set Y.toSheafedSpace) := Subtype.range_coe
  have sub (i : ι) : Set.range (w i).val.hom.base ⊆ Set.range r.val.hom.base := by
    rw [hr]
    exact le_iSup (fun i => (⟨Set.range (w i).val.hom.base, (hw i).base_open.isOpen_range⟩ :
      Opens Y.toSheafedSpace)) i
  obtain ⟨h, hfac⟩ := factor_through_open r f (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, z, rfl⟩ := cover x
    exact sub i ⟨z, rfl⟩)
  choose v hv vfac using fun i => IsOpenImmersion.factor_through (j := r) (f := w i) (sub i)
  have vcov (x : (Y.restrict R).toSheafedSpace) : ∃ i, x ∈ Set.range (v i).val.hom.base := by
    obtain ⟨i, p, hp⟩ := Opens.mem_iSup.mp x.property
    exact ⟨i, p, Subtype.ext ((congrArg (fun m : V i ⟶ Y => m.val.hom.base p) (vfac i)).trans hp)⟩
  obtain ⟨inv, hi, _⟩ := existsUnique_openCover_desc v vcov j (by
    intro i k
    let l := openBaseChangeFst (v i) (v k)
    let b := openBaseChangeSnd (v i) (v k)
    let t := l ≫ w i
    have : SheafedSpace.IsOpenImmersion t.val :=
      inferInstanceAs (SheafedSpace.IsOpenImmersion (l.val ≫ (w i).val))
    apply hom_ext_open_of_dense_iso sep sq dense t
    · exact Category.assoc _ _ _
    · change (b ≫ j k) ≫ f = l ≫ w i
      rw [Category.assoc, ← show w k = j k ≫ f from rfl, ← vfac k, ← vfac i, ← Category.assoc,
        ← (openBaseChange_isPullback (v i) (v k)).w, Category.assoc])
  have hvf (i : ι) : j i ≫ h = v i := (cancel_mono r).mp (by
    rw [Category.assoc, hfac, vfac])
  have hinv : h ≫ inv = 𝟙 _ := by
    apply hom_ext_openCover j cover
    intro i
    rw [← Category.assoc, hvf, hi, Category.comp_id]
  have invh : inv ≫ h = 𝟙 _ := by
    apply hom_ext_openCover v vcov
    intro i
    rw [← Category.assoc, hi, hvf, Category.comp_id]
  exact (isOpenImmersion_iff_exists_iso_restrict f).mpr ⟨R, ⟨h, inv, hinv, invh⟩, hfac⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {U X Y Z T B M P V : PointedMonoidScheme.{u}}

private theorem eq_over_iso {s : U ⟶ X} {g : X ⟶ Y} {o : U ⟶ Y}
    (sq : IsPullback s (𝟙 U) g o) (a : Z ⟶ X) (b : Z ⟶ U) (eq : a ≫ g = b ≫ o) :
    a = b ≫ s := by
  obtain ⟨l, h, h'⟩ := sq.exists_lift a b eq
  rw [Category.comp_id] at h'
  exact h' ▸ h.symm

/-- A closed subscheme of the product through which the common open factors
is still isomorphic to that open above the prescribed locus. -/
theorem isoOver_closed_transform {g : X ⟶ Y} {p : Z ⟶ Y} {o : U ⟶ Y}
    {s : U ⟶ X} {u : U ⟶ Z} (src : IsPullback s (𝟙 U) g o)
    (base : IsPullback u (𝟙 U) p o)
    {x : P ⟶ X} {z : P ⟶ Z} (prod : IsPullback x z g p)
    {k : T ⟶ P} (closed : IsClosedImmersion k) {l : U ⟶ T}
    (sx : l ≫ k ≫ x = s) (sz : l ≫ k ≫ z = u) : IsPullback l (𝟙 U) (k ≫ z) u := by
  have : Mono k := closed.mono
  apply IsPullback.of_isLimit' ⟨by simpa only [Category.id_comp] using sz⟩
  apply PullbackCone.isLimitAux'
  intro c
  have comm : (c.fst ≫ k ≫ x) ≫ g = c.snd ≫ o := by
    suffices h : (c.fst ≫ k ≫ z) ≫ p = c.snd ≫ o by
      simpa only [Category.assoc, prod.w] using h
    rw [c.condition, Category.assoc, base.w, Category.id_comp]
  have eq := eq_over_iso src _ _ comm
  refine ⟨c.snd,(cancel_mono k).mp (prod.hom_ext ?_ ?_),Category.comp_id _,?_⟩
  · change ((c.snd ≫ l) ≫ k) ≫ x = (c.fst ≫ k) ≫ x
    simpa only [Category.assoc, sx] using eq.symm
  · change ((c.snd ≫ l) ≫ k) ≫ z = (c.fst ≫ k) ≫ z
    simpa only [Category.assoc, sz] using c.condition.symm
  · intro a _ h
    change a ≫ 𝟙 U = c.snd at h
    exact (Category.comp_id a).symm.trans h

/-- On an affine source chart that lifts openly to an intermediate model,
the strict transform in the final model is that open pulled back.
The intermediate model is separated and preserves the common open. -/
theorem isOpenImmersion_transform_chart_of_open_model
    {g : X ⟶ Y} {p : Z ⟶ Y} {o : U ⟶ Y} {s : U ⟶ X} {u : U ⟶ Z}
    (src : IsPullback s (𝟙 U) g o) (base : IsPullback u (𝟙 U) p o)
    (du : InjectiveOnSections u) {x : P ⟶ X} {z : P ⟶ Z} (prod : IsPullback x z g p)
    {k : T ⟶ P} (closed : IsClosedImmersion k) {l : U ⟶ T} (dl : InjectiveOnSections l)
    (sx : l ≫ k ≫ x = s) (sz : l ≫ k ≫ z = u)
    {i : B ⟶ X} [SheafedSpace.IsOpenImmersion i.val]
    {q : M ⟶ Y} (sep : IsSeparated q) {sm : U ⟶ M} (mid : IsPullback sm (𝟙 U) q o)
    {r : Z ⟶ M} (rfac : r ≫ q = p) {v : B ⟶ M} [SheafedSpace.IsOpenImmersion v.val]
    (vfac : v ≫ q = i ≫ g) {a : V ⟶ T} {b : V ⟶ B} (chart : IsPullback a b (k ≫ x) i) :
    SheafedSpace.IsOpenImmersion (a ≫ k ≫ z).val := by
  let e := openBaseChangeFst r v
  let c := openBaseChangeSnd r v
  have mod := openBaseChange_isPullback r v
  have ia := (openPullback_properties chart).1
  let dom := openBaseChangeSnd l a
  let top := openBaseChangeFst l a
  have ud := openBaseChange_isPullback l a
  have eq1 : (b ≫ v) ≫ q = (a ≫ k ≫ z ≫ r) ≫ q := by
    rw [Category.assoc,vfac, ← Category.assoc, ← chart.w]
    simp only [Category.assoc,rfac,prod.w]
  have atU (m : V ⟶ M) (hm : m ≫ q = (a ≫ k ≫ z ≫ r) ≫ q) : dom ≫ m = top ≫ sm := by
    apply eq_over_iso mid
    calc
      (dom ≫ m) ≫ q = dom ≫ a ≫ k ≫ z ≫ p := by simp only [Category.assoc,hm,rfac]
      _ = top ≫ u ≫ p := by
        rw [← Category.assoc dom a, ← ud.w]
        change (top ≫ l) ≫ k ≫ z ≫ p = top ≫ u ≫ p
        simpa only [Category.assoc] using congrArg (fun w => top ≫ w ≫ p) sz
      _ = top ≫ o := by rw [base.w,Category.id_comp]
  have bc : b ≫ v = (a ≫ k ≫ z) ≫ r := by
    simpa only [Category.assoc] using
      (dl.restrict_open ud).hom_ext_of_separated sep eq1 ((atU _ eq1).trans (atU _ rfl).symm)
  obtain ⟨forward, fe, fc⟩ := mod.exists_lift (a ≫ k ≫ z) b bc.symm
  change forward ≫ e = _ at fe
  change forward ≫ c = _ at fc
  let asc := prod.lift (c ≫ i) e (by
    calc
      (c ≫ i) ≫ g = (c ≫ v) ≫ q := by simp only [Category.assoc, vfac]
      _ = e ≫ p := by rw [← mod.w, Category.assoc, rfac])
  have ascx : asc ≫ x = c ≫ i := prod.lift_fst _ _ _
  have ascz : asc ≫ z = e := prod.lift_snd _ _ _
  let d := openBaseChangeSnd u e
  let n := openBaseChangeFst u e
  have slice := openBaseChange_isPullback u e
  have agree : (n ≫ l) ≫ k = d ≫ asc := by
    apply prod.hom_ext
    · simp only [Category.assoc, sx, ascx]
      apply Eq.symm
      apply eq_over_iso src
      have H : (d ≫ asc ≫ x) ≫ g = n ≫ o := by
        rw [Category.assoc,Category.assoc,prod.w, ← Category.assoc asc z, ascz,
          ← Category.assoc, ← slice.w, Category.assoc,base.w,Category.id_comp]
      simpa only [ascx] using H
    · simpa only [Category.assoc,sz,ascz] using slice.w
  obtain ⟨h, hk, _⟩ := (du.restrict_open slice).factor_closed asc k closed (n ≫ l) agree
  obtain ⟨backward, ba, bb⟩ := chart.exists_lift h c (by rw [←Category.assoc,hk,ascx])
  have fb : forward ≫ backward = 𝟙 _ := by
    apply chart.hom_ext
    · have : Mono k := closed.mono
      apply (cancel_mono k).mp
      apply prod.hom_ext
      · simp only [Category.assoc, ba, hk, ascx, Category.id_comp]
        rw [← Category.assoc, fc, ← chart.w]
      · simp only [Category.assoc, ba, hk, ascz, Category.id_comp, fe]
    · simp only [Category.assoc, bb, fc, Category.id_comp]
  have bf : backward ≫ forward = 𝟙 _ := by
    apply (cancel_mono e).mp
    simp only [Category.assoc, fe, ← Category.assoc backward a, ba, ← Category.assoc h k,
      hk, ascz,Category.id_comp]
  let E := (⟨forward,backward,fb,bf⟩ : V ≅ _)
  have : IsIso forward.val := (forgetToSheafedSpace.mapIso E).isIso_hom
  rw [← fe]
  exact inferInstanceAs (SheafedSpace.IsOpenImmersion (forward.val ≫ e.val))

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {U X Y Z P : PointedMonoidScheme.{u}}

/-- Existence of the strict transform together with a schematically dense open
in it, using the two pullback identifications over the common open. -/
theorem exists_strictTransform_with_dense_open {g : X ⟶ Y} {p : Z ⟶ Y}
    {o : U ⟶ Y} [ho : SheafedSpace.IsOpenImmersion o.val] (qc : IsQuasiCompact o)
    {s : U ⟶ X} {u : U ⟶ Z} (src : IsPullback s (𝟙 U) g o)
    (base : IsPullback u (𝟙 U) p o) {x : P ⟶ X} {z : P ⟶ Z} (prod : IsPullback x z g p) :
    ∃ (T : PointedMonoidScheme.{u}) (l : U ⟶ T) (k : T ⟶ P),
      IsStrictTransform prod o l k ∧ IsSchematicallyDense l ∧
      l ≫ k ≫ x = s ∧ l ≫ k ≫ z = u ∧ IsPullback l (𝟙 U) (k ≫ z) u := by
  have hu := (openPullback_properties base).1
  let a := prod.lift s u (src.w.trans base.w.symm)
  have ax : a ≫ x = s := prod.lift_fst _ _ _
  have az : a ≫ z = u := prod.lift_snd _ _ _
  have sq : IsPullback a (𝟙 U) z u := by
    simpa only [Category.id_comp] using isoOver_closed_transform src base prod
      (isClosedImmersion_of_isIso (𝟙 P)) (l := a) (by simpa using ax) (by simpa using az)
  have qc' := (qc.baseChange base.flip).baseChange sq.flip
  obtain ⟨T, l, k, image, dense⟩ := exists_schematicImage a qc'
  have sx : l ≫ k ≫ x = s := by rw [← Category.assoc,image.fac,ax]
  have sz : l ≫ k ≫ z = u := by rw [← Category.assoc,image.fac,az]
  have sqq := isoOver_closed_transform src base prod image.closed sx sz
  refine ⟨T,l,k,⟨ho,?_,?_,?_⟩,⟨(openPullback_properties sqq).1,dense⟩,sx,sz,sqq⟩
  · rwa [Category.assoc,sx]
  · rwa [Category.assoc,sz]
  · rwa [image.fac]

end NagataVerification.PointedMonoidScheme
