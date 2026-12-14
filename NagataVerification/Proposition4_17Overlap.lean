import NagataVerification.Corollary4_10Graph
import NagataVerification.Construction2_30Gluing
import NagataVerification.Definition4_2
import NagataVerification.Theorem3_15
import NagataVerification.Lemma4_12

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# The mixed diagonals in binary compactification

The proper extension used in Proposition 4.17 comes from a strict
transform of a closed graph. Its map into the product of the ambient
model and the scheme being compactified is a closed immersion. Restricting
this graph to the chosen open gives the mixed diagonal in the two-piece
gluing.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X Y S : PointedMonoidScheme.{u}}

/-- In Proposition 4.17 the chosen open contains the common chart and
avoids the closure of the complement of that chart in the extension open.
These conditions identify the mixed diagonal with an open restriction of
the closed extension graph. -/
theorem closed_mixed_graph_of_binary_neighborhood
    {V O U : PointedMonoidScheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (i : V ⟶ Y) (o : O ⟶ Y) [SheafedSpace.IsOpenImmersion o.val]
    (a : U ⟶ V) [SheafedSpace.IsOpenImmersion a.val] (b : U ⟶ O)
    (fac : a ≫ i = b ≫ o) (C : Set Y.toSheafedSpace)
    (boundary : ∀ t, t ∉ Set.range a.val.hom.base → i.val.hom.base t ∈ C)
    (avoid : Disjoint (Set.range o.val.hom.base) C)
    (v : V ⟶ pullback f g) (closed : IsClosedImmersion v) (right : v ≫ pullback.snd f g = i) :
    ∃ k : U ⟶ pullback f (o ≫ g), IsClosedImmersion k ∧
      k ≫ pullback.fst _ _ = a ≫ v ≫ pullback.fst _ _ ∧ k ≫ pullback.snd _ _ = b := by
  have range : Set.range a.val.hom.base = i.val.hom.base ⁻¹' Set.range o.val.hom.base := by
    ext t
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨b.val.hom.base s, (congrArg (fun m : U ⟶ Y => m.val.hom.base s) fac).symm⟩
    · intro hit
      by_contra miss
      exact Set.disjoint_left.mp avoid hit (boundary t miss)
  exact closed_graph_change_of_model f g o v closed i right a b
    (isPullback_of_open_range fac range)

/-- Apply the preceding graph restriction to the actual pushout charts of
a binary compactification. -/
theorem isSeparated_of_binary_neighborhood
    {V O U W : PointedMonoidScheme.{u}} (w : W ⟶ S)
    (x : X ⟶ W) (j : O ⟶ W) [SheafedSpace.IsOpenImmersion x.val]
    [SheafedSpace.IsOpenImmersion j.val]
    (cover : ∀ t : W.toSheafedSpace,
      t ∈ Set.range x.val.hom.base ∨ t ∈ Set.range j.val.hom.base)
    (hx : IsSeparated (x ≫ w)) (hj : IsSeparated (j ≫ w))
    (g : Y ⟶ S) (i : V ⟶ Y) (o : O ⟶ Y) [SheafedSpace.IsOpenImmersion o.val]
    (over : o ≫ g = j ≫ w)
    (a : U ⟶ V) [SheafedSpace.IsOpenImmersion a.val] (b : U ⟶ O)
    (fac : a ≫ i = b ≫ o) (C : Set Y.toSheafedSpace)
    (boundary : ∀ t, t ∉ Set.range a.val.hom.base → i.val.hom.base t ∈ C)
    (avoid : Disjoint (Set.range o.val.hom.base) C)
    (v : V ⟶ pullback (x ≫ w) g) (closed : IsClosedImmersion v)
    (right : v ≫ pullback.snd _ _ = i)
    (sq : IsPullback (a ≫ v ≫ pullback.fst _ _) b x j) : IsSeparated w := by
  obtain ⟨k, hk, left, right⟩ := closed_mixed_graph_of_binary_neighborhood
    (x ≫ w) g i o a b fac C boundary avoid v closed right
  let P (s : O ⟶ S) := ∃ k : U ⟶ pullback (x ≫ w) s, IsClosedImmersion k ∧
    k ≫ pullback.fst _ _ = a ≫ v ≫ pullback.fst _ _ ∧ k ≫ pullback.snd _ _ = b
  have h : P (o ≫ g) := ⟨k, hk, left, right⟩
  obtain ⟨k', hk', left', right'⟩ := (over ▸ h : P (j ≫ w))
  exact isSeparated_of_closed_overlap w x j cover hx hj sq k' hk' left' right' 

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme.BinaryOpenGluing

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {A B U : PointedMonoidScheme.{u}} (a : U ⟶ A) (b : U ⟶ B)
  [SheafedSpace.IsOpenImmersion a.val] [SheafedSpace.IsOpenImmersion b.val]

private abbrev piece (A B : PointedMonoidScheme.{u}) : Bool → PointedMonoidScheme.{u}
  | false => A
  | true => B

private abbrev pair (A B U : PointedMonoidScheme.{u}) : Bool → Bool → PointedMonoidScheme.{u}
  | false, false => A
  | true, true => B
  | false, true | true, false => U

private def inc : (i j : Bool) → (pair A B U i j).toSheafedSpace ⟶ (piece A B i).toSheafedSpace
  | false, false | true, true => 𝟙 _
  | false, true => a.val
  | true, false => b.val

private instance (i j : Bool) : SheafedSpace.IsOpenImmersion (inc a b i j) := by
  cases i <;> cases j <;> dsimp [inc] <;> infer_instance

private def swap (i j : Bool) :
    (pair A B U i j).toSheafedSpace ⟶ (pair A B U j i).toSheafedSpace := by
  cases i <;> cases j <;> exact 𝟙 _

private noncomputable def cycle (i j k : Bool) :
    pullback (inc a b i j) (inc a b i k) ⟶ pullback (inc a b j k) (inc a b j i) := by
  cases i <;> cases j <;> cases k
  · exact 𝟙 _
  · exact (pullbackSymmetry _ _).hom
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact pullback.lift (pullback.fst _ _ ≫ b.val) (pullback.fst _ _) (Category.comp_id _)
  · exact pullback.lift (pullback.fst _ _ ≫ a.val) (pullback.fst _ _) (Category.comp_id _)
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact (pullbackSymmetry _ _).hom
  · exact 𝟙 _

private theorem cycle_fac (i j k : Bool) :
    cycle a b i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ swap i j := by
  cases i <;> cases j <;> cases k <;> simp only [cycle, swap, Category.comp_id, Category.id_comp]
  all_goals first | exact (fst_eq_snd_of_mono_eq _).symm | exact pullback.lift_snd _ _ _

private theorem cycle_cocycle (i j k : Bool) :
    cycle a b i j k ≫ cycle a b j k i ≫ cycle a b k i j = 𝟙 _ := by
  cases i <;> cases j <;> cases k <;> apply (cancel_mono (pullback.fst _ _)).mp
  all_goals simp only [cycle, Category.id_comp, Category.comp_id, Category.assoc,
    pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
    pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_fst_assoc]
  all_goals
    first
    | exact fst_eq_snd_of_mono_eq _
    | exact (fst_eq_snd_of_mono_eq _).symm
    | simpa only [inc, Category.comp_id] using
        (pullback.condition (f := 𝟙 A.toSheafedSpace) (g := a.val)).symm
    | simpa only [inc, Category.comp_id] using
        (pullback.condition (f := 𝟙 B.toSheafedSpace) (g := b.val)).symm

private noncomputable def data : SheafedSpace.GlueData PointedCommMonCat.{u} where
  J := ULift.{u} Bool
  U i := (piece A B i.down).toSheafedSpace
  V p := (pair A B U p.1.down p.2.down).toSheafedSpace
  f i j := inc a b i.down j.down
  f_id i := by obtain ⟨_ | _⟩ := i <;> exact inferInstanceAs (IsIso (𝟙 _))
  t i j := swap i.down j.down
  t_id i := by obtain ⟨_ | _⟩ := i <;> rfl
  t' i j k := cycle a b i.down j.down k.down
  t_fac i j k := cycle_fac a b i.down j.down k.down
  cocycle i j k := cycle_cocycle a b i.down j.down k.down
  f_open := inferInstance

/-- The gluing of two arbitrary pointed monoid schemes along a common open. -/
noncomputable def scheme : PointedMonoidScheme.{u} :=
  glue (data a b) (fun i => piece A B i.down) (fun _ => Iso.refl _)

/-- The first chart of the gluing. -/
noncomputable def inl : A ⟶ scheme a b :=
  glueι (data a b) (fun i => piece A B i.down) (fun _ => Iso.refl _) ⟨false⟩

/-- The second chart of the gluing. -/
noncomputable def inr : B ⟶ scheme a b :=
  glueι (data a b) (fun i => piece A B i.down) (fun _ => Iso.refl _) ⟨true⟩

instance : SheafedSpace.IsOpenImmersion (inl a b).val :=
  glueι_isOpenImmersion (data a b) _ _ ⟨false⟩

instance : SheafedSpace.IsOpenImmersion (inr a b).val :=
  glueι_isOpenImmersion (data a b) _ _ ⟨true⟩

theorem cover (x : (scheme a b).toSheafedSpace) :
    x ∈ Set.range (inl a b).val.hom.base ∨ x ∈ Set.range (inr a b).val.hom.base := by
  obtain ⟨⟨i⟩, y, hy⟩ := glueι_jointly_surjective (data a b)
    (fun i => piece A B i.down) (fun _ => Iso.refl _) x
  cases i
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

/-- The charts intersect in precisely the prescribed open. -/
theorem overlap : IsPullback a b (inl a b) (inr a b) := by
  let D := data a b
  have comm : a ≫ inl a b = b ≫ inr a b := by
    apply Subtype.ext
    have h := D.toGlueData.glue_condition ⟨false⟩ ⟨true⟩
    change a.val ≫ (𝟙 _ ≫ D.toGlueData.ι ⟨false⟩) = b.val ≫ (𝟙 _ ≫ D.toGlueData.ι ⟨true⟩)
    change 𝟙 U.toSheafedSpace ≫ b.val ≫ D.toGlueData.ι ⟨true⟩ =
      a.val ≫ D.toGlueData.ι ⟨false⟩ at h
    simpa only [Category.id_comp] using h.symm
  apply IsPullback.of_isLimit' ⟨comm⟩
  apply PullbackCone.isLimitAux'
  intro c
  have cond : c.fst.val ≫ D.toGlueData.ι ⟨false⟩ = c.snd.val ≫ D.toGlueData.ι ⟨true⟩ := by
    have h := congrArg Subtype.val c.condition
    change c.fst.val ≫ (𝟙 _ ≫ D.toGlueData.ι ⟨false⟩) =
      c.snd.val ≫ (𝟙 _ ≫ D.toGlueData.ι ⟨true⟩) at h
    simpa only [Category.id_comp] using h
  obtain ⟨l, hl, hr⟩ := PullbackCone.IsLimit.lift'
    (D.vPullbackConeIsLimit ⟨false⟩ ⟨true⟩) c.fst.val c.snd.val cond
  have left : l ≫ a.val = c.fst.val := hl
  have right : l ≫ b.val = c.snd.val := by
    change l ≫ 𝟙 U.toSheafedSpace ≫ b.val = c.snd.val at hr
    exact (congrArg (l ≫ ·) (Category.id_comp b.val)).symm.trans hr
  let m : c.pt ⟶ U :=
    ⟨l, PointedMonoidSheafedSpace.isLocal_of_comp_openImmersion _ _ (left ▸ c.fst.property)⟩
  have hm : m ≫ a = c.fst := Subtype.ext left
  refine ⟨m, hm, Subtype.ext right, ?_⟩
  intro n h _
  exact (cancel_mono a).mp (h.trans hm.symm)

private def mapOnPiece {T : PointedMonoidScheme.{u}} (f : A ⟶ T) (g : B ⟶ T) :
    (i : ULift.{u} Bool) → piece A B i.down ⟶ T
  | ⟨false⟩ => f
  | ⟨true⟩ => g

private theorem compatible {T : PointedMonoidScheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (h : a ≫ f = b ≫ g) (i j : ULift.{u} Bool) :
    (data a b).f i j ≫ (Iso.refl _).inv ≫ (mapOnPiece f g i).val =
      (data a b).t i j ≫ (data a b).f j i ≫ (Iso.refl _).inv ≫ (mapOnPiece f g j).val := by
  have c : a.val ≫ f.val = b.val ≫ g.val := congrArg Subtype.val h
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;>
    simp only [data, mapOnPiece, inc, swap, Iso.refl_inv, Category.id_comp, c]

/-- The map out of the gluing specified by two compatible chart maps. -/
noncomputable def desc {T : PointedMonoidScheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (h : a ≫ f = b ≫ g) : scheme a b ⟶ T :=
  glueDesc (data a b) _ (fun _ => Iso.refl _) T (mapOnPiece f g) (compatible a b f g h)

@[reassoc] theorem inl_desc {T : PointedMonoidScheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (h : a ≫ f = b ≫ g) : inl a b ≫ desc a b f g h = f :=
  glueι_glueDesc (data a b) _ (fun _ => Iso.refl _) T (mapOnPiece f g) (compatible a b f g h)
    ⟨false⟩

@[reassoc] theorem inr_desc {T : PointedMonoidScheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (h : a ≫ f = b ≫ g) : inr a b ≫ desc a b f g h = g :=
  glueι_glueDesc (data a b) _ (fun _ => Iso.refl _) T (mapOnPiece f g) (compatible a b f g h)
    ⟨true⟩

/-- The gluing has the pushout universal property for local maps. -/
theorem isPushout : IsPushout a b (inl a b) (inr a b) := by
  apply IsPushout.of_isColimit' ⟨(overlap a b).w⟩
  apply PushoutCocone.isColimitAux'
  intro c
  let f := desc a b c.inl c.inr c.condition
  have hl : inl a b ≫ f = c.inl := inl_desc _ _ _ _ _
  have hr : inr a b ≫ f = c.inr := inr_desc _ _ _ _ _
  refine ⟨f, hl, hr, ?_⟩
  intro m ml mr
  apply glue_hom_ext (data a b) (fun i => piece A B i.down) (fun _ => Iso.refl _)
  rintro ⟨_ | _⟩
  · exact ml.trans hl.symm
  · exact mr.trans hr.symm

/-- A two-piece gluing of finite-type morphisms is of finite type. -/
theorem ofFiniteType_desc {S : PointedMonoidScheme.{u}} (f : A ⟶ S) (g : B ⟶ S)
    (h : a ≫ f = b ≫ g) (hf : OfFiniteType f) (hg : OfFiniteType g) :
    OfFiniteType (desc a b f g h) := by
  let w := desc a b f g h
  let d := inl a b
  let e := inr a b
  have dh : d ≫ w = f := inl_desc _ _ _ _ _
  have eh : e ≫ w = g := inr_desc _ _ _ _ _
  constructor
  · have extend {T : PointedMonoidScheme.{u}} (i : T ⟶ scheme a b)
        [SheafedSpace.IsOpenImmersion i.val] (t : T ⟶ S) (hw : i ≫ w = t)
        (ht : LocallyOfFiniteType t) (y : T.toSheafedSpace) :
        ∃ (C D : PointedCommMonCat.{u}) (l : affine D ⟶ scheme a b)
          (r : affine C ⟶ S) (k : C →*₀ D),
          SheafedSpace.IsOpenImmersion l.val ∧ SheafedSpace.IsOpenImmersion r.val ∧
          i.val.hom.base y ∈ Set.range l.val.hom.base ∧ l ≫ w = affineMap k ≫ r ∧
          MonoidFiniteType k := by
      obtain ⟨C, D, j, r, k, hj, hr, ⟨v, hv⟩, fac, ft⟩ := ht y
      exact ⟨C, D, j ≫ i, r, k,
        inferInstanceAs (SheafedSpace.IsOpenImmersion (j.val ≫ i.val)), hr,
        ⟨v, congrArg i.val.hom.base hv⟩, by rw [Category.assoc, hw, fac], ft⟩
    intro x
    rcases cover a b x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact extend d f dh hf.1 y
    · exact extend e g eh hg.1 y
  · intro T ho hc
    let F := f.val.hom.base ⁻¹' T
    let G := g.val.hom.base ⁻¹' T
    have hfd (x : A.toSheafedSpace) : w.val.hom.base (d.val.hom.base x) = f.val.hom.base x :=
      congrArg (fun m : A ⟶ S => m.val.hom.base x) dh
    have hge (x : B.toSheafedSpace) : w.val.hom.base (e.val.hom.base x) = g.val.hom.base x :=
      congrArg (fun m : B ⟶ S => m.val.hom.base x) eh
    have eq : w.val.hom.base ⁻¹' T = d.val.hom.base '' F ∪ e.val.hom.base '' G := by
      ext z
      constructor
      · intro hit
        rcases cover a b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact Or.inl ⟨x, (congrArg (· ∈ T) (hfd x)).mp hit, rfl⟩
        · exact Or.inr ⟨y, (congrArg (· ∈ T) (hge y)).mp hit, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact (congrArg (· ∈ T) (hfd x)).mpr hx
        · exact (congrArg (· ∈ T) (hge y)).mpr hy
    rw [show (desc a b f g h).val.hom.base ⁻¹' T = _ from eq]
    exact ((hf.2 T ho hc).image d.val.hom.base.hom.continuous).union
      ((hg.2 T ho hc).image e.val.hom.base.hom.continuous)

/-- A closed immersion from the common open to the product of two separated
models gives a separated gluing of those models. -/
theorem isSeparated_desc {S : PointedMonoidScheme.{u}} (f : A ⟶ S) (g : B ⟶ S)
    (h : a ≫ f = b ≫ g) (hf : IsSeparated f) (hg : IsSeparated g)
    (k : U ⟶ pullback f g) (closed : IsClosedImmersion k)
    (left : k ≫ pullback.fst _ _ = a) (right : k ≫ pullback.snd _ _ = b) :
    IsSeparated (desc a b f g h) := by
  let w := desc a b f g h
  let C (s : A ⟶ S) (t : B ⟶ S) :=
    ∃ k : U ⟶ pullback s t, IsClosedImmersion k ∧
      k ≫ pullback.fst _ _ = a ∧ k ≫ pullback.snd _ _ = b
  have result : C (inl a b ≫ w) (inr a b ≫ w) := by
    rw [show inl a b ≫ w = f from inl_desc _ _ _ _ _,
      show inr a b ≫ w = g from inr_desc _ _ _ _ _]
    exact ⟨k, closed, left, right⟩
  obtain ⟨v, hv, vl, vr⟩ := result
  exact isSeparated_of_closed_overlap w _ _ (cover a b)
    (by simpa only [w, inl_desc] using hf) (by simpa only [w, inr_desc] using hg)
    (overlap a b) v hv vl vr

end NagataVerification.PointedMonoidScheme.BinaryOpenGluing

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace
universe u
variable {X Y T : PointedMonoidScheme.{u}}

/-- A compact subset contained in an open has a compact open neighborhood
lying in the same open. -/
theorem exists_compact_open_neighborhood (K U : Set X.toSheafedSpace)
    (cK : IsCompact K) (oU : IsOpen U) (sub : K ⊆ U) :
    ∃ O : Opens X.toSheafedSpace, IsCompact (O : Set X.toSheafedSpace) ∧ K ⊆ O ∧
      (O : Set X.toSheafedSpace) ⊆ U := by
  classical
  choose A j hj hit inside using fun x : K =>
    exists_affine_in_open X U oU x.val (sub x.property)
  let N (x : K) := Set.range (j x).val.hom.base
  have ho (x : K) : IsOpen (N x) := (hj x).base_open.isOpen_range
  obtain ⟨t, ht⟩ := cK.elim_finite_subcover N ho (fun x h => Set.mem_iUnion.mpr ⟨⟨x, h⟩, hit _⟩)
  exact ⟨⟨⋃ x ∈ t, N x, isOpen_iUnion fun x => isOpen_iUnion fun _ => ho x⟩,
    t.isCompact_biUnion (fun x _ => isCompact_range_affine (j x)), ht,
    Set.iUnion_subset fun x => Set.iUnion_subset fun _ => inside x⟩

/-- Pulling a closure back along a morphism that is an isomorphism near
that closure gives the closure of the inverse image. -/
theorem IsIsoOver.preimage_closure {p : T ⟶ X} {W : Opens X.toSheafedSpace}
    (over : IsIsoOver p W) (K : Set X.toSheafedSpace) (near : closure K ⊆ W) :
    p.val.hom.base ⁻¹' closure K = closure (p.val.hom.base ⁻¹' K) := by
  apply Set.Subset.antisymm _ (p.val.hom.base.hom.continuous.closure_preimage_subset K)
  obtain ⟨l, square⟩ := over
  have range := (openPullback_properties square).2
  let j := X.ofRestrict W
  have fac : l ≫ p = j := by simpa only [Category.id_comp] using square.w
  have map (z : (X.restrict W).toSheafedSpace) :
      p.val.hom.base (l.val.hom.base z) = j.val.hom.base z :=
    congrArg (fun q : X.restrict W ⟶ X => q.val.hom.base z) fac
  intro t hit
  obtain ⟨z, rfl⟩ : t ∈ Set.range l.val.hom.base := by
    rw [range]
    exact ⟨⟨p.val.hom.base t, near hit⟩, rfl⟩
  have hz : z ∈ closure (j.val.hom.base ⁻¹' K) :=
    (ofRestrict_isOpenImmersion X W).base_open.isOpenMap.preimage_closure_subset_closure_preimage
      ((congrArg (· ∈ closure K) (map z)).mp hit)
  have sub : l.val.hom.base '' (j.val.hom.base ⁻¹' K) ⊆ p.val.hom.base ⁻¹' K := by
    rintro _ ⟨r, hr, rfl⟩
    exact (congrArg (· ∈ K) (map r)).mpr hr
  exact closure_mono sub (image_closure_subset_closure_image l.val.hom.base.hom.continuous
    ⟨z, hz, rfl⟩)

/-- The two excluded closures have disjoint inverse images on the
comparison model. -/
theorem disjoint_binary_boundary_preimages {p : T ⟶ X} (q : T ⟶ Y) {W : Opens X.toSheafedSpace}
    (over : IsIsoOver p W) (K : Set X.toSheafedSpace) (near : closure K ⊆ W)
    (L D : Set Y.toSheafedSpace) (maps : Set.MapsTo q.val.hom.base (p.val.hom.base ⁻¹' K) L)
    (disj : Disjoint (closure L) D) :
    Disjoint (p.val.hom.base ⁻¹' closure K) (q.val.hom.base ⁻¹' D) := by
  rw [over.preimage_closure K near]
  exact Set.disjoint_left.mpr fun _ hit => Set.disjoint_left.mp disj
    (maps.closure q.val.hom.base.hom.continuous hit)

/-- Choose the neighborhoods in binary compactification. The inverse
images of the excluded closed subsets are disjoint. The neighborhoods
contain the prescribed compact sets and their inverse images still cover
the whole comparison model. -/
theorem exists_binary_compact_open_neighborhoods (p : T ⟶ X) (q : T ⟶ Y)
    (cT : IsQuasiCompactScheme T) (C K : Set X.toSheafedSpace) (D L : Set Y.toSheafedSpace)
    (closedC : IsClosed C) (closedD : IsClosed D) (cK : IsCompact K) (cL : IsCompact L)
    (hK : Disjoint K C) (hL : Disjoint L D)
    (disj : Disjoint (p.val.hom.base ⁻¹' C) (q.val.hom.base ⁻¹' D)) :
    ∃ (O : Opens X.toSheafedSpace) (P : Opens Y.toSheafedSpace),
      IsCompact (O : Set X.toSheafedSpace) ∧ IsCompact (P : Set Y.toSheafedSpace) ∧
      K ⊆ O ∧ L ⊆ P ∧ (O : Set X.toSheafedSpace) ⊆ Cᶜ ∧ (P : Set Y.toSheafedSpace) ⊆ Dᶜ ∧
      ∀ t : T.toSheafedSpace, p.val.hom.base t ∈ O ∨ q.val.hom.base t ∈ P := by
  classical
  let : CompactSpace T.toSheafedSpace := ⟨cT⟩
  have cQ := (closedC.preimage p.val.hom.base.hom.continuous).isCompact.image
    q.val.hom.base.hom.continuous
  have sQ : L ∪ q.val.hom.base '' (p.val.hom.base ⁻¹' C) ⊆ Dᶜ := by
    rintro _ (h | ⟨t, ht, rfl⟩)
    · exact Set.disjoint_left.mp hL h
    · exact Set.disjoint_left.mp disj ht
  obtain ⟨P, cP, LP, PD⟩ := exists_compact_open_neighborhood _ _ (cL.union cQ)
    closedD.isOpen_compl sQ
  let E := q.val.hom.base ⁻¹' (P : Set Y.toSheafedSpace)ᶜ
  have cE : IsCompact E := (P.isOpen.isClosed_compl.preimage q.val.hom.base.hom.continuous).isCompact
  have sO : K ∪ p.val.hom.base '' E ⊆ Cᶜ := by
    rintro _ (h | ⟨t, ht, rfl⟩)
    · exact Set.disjoint_left.mp hK h
    · exact fun h => ht (LP (Or.inr ⟨t, h, rfl⟩))
  obtain ⟨O, cO, KO, OC⟩ := exists_compact_open_neighborhood _ _
    (cK.union (cE.image p.val.hom.base.hom.continuous)) closedC.isOpen_compl sO
  refine ⟨O, P, cO, cP, Set.Subset.trans Set.subset_union_left KO,
    Set.Subset.trans Set.subset_union_left LP, OC, PD, ?_⟩
  intro t
  by_cases hit : q.val.hom.base t ∈ P
  · exact Or.inr hit
  · exact Or.inl (KO (Or.inr ⟨t, hit, rfl⟩))

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme.BinaryOpenGluing
open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {A B H U : PointedMonoidScheme.{u}} (a : H ⟶ A) (b : H ⟶ B)
  [SheafedSpace.IsOpenImmersion a.val] [SheafedSpace.IsOpenImmersion b.val]

/-- A cancellable boundary on the two charts is a cancellable boundary
on the glued scheme. -/
theorem hasCancellableBoundary (W : Opens (scheme a b).toSheafedSpace)
    (hA : HasCancellableBoundary A ((Opens.map (inl a b).val.hom.base).obj W))
    (hB : HasCancellableBoundary B ((Opens.map (inr a b).val.hom.base).obj W)) :
    HasCancellableBoundary (scheme a b) W := by
  have localChart {T : PointedMonoidScheme.{u}} (i : T ⟶ scheme a b)
      [SheafedSpace.IsOpenImmersion i.val]
      (h : HasCancellableBoundary T ((Opens.map i.val.hom.base).obj W)) (y : T.toSheafedSpace) :
      ∃ (D : PointedCommMonCat.{u}) (k : affine D ⟶ scheme a b) (t : D),
        SheafedSpace.IsOpenImmersion k.val ∧ i.val.hom.base y ∈ Set.range k.val.hom.base ∧
        (∀ s r : D, t * s = t * r → s = r) ∧
        k.val.hom.base ⁻¹' (W : Set _) = basicOpen t := by
    obtain ⟨D, j, t, hj, ⟨x, hx⟩, regular, eq⟩ := h y
    exact ⟨D, j ≫ i, t, inferInstanceAs (SheafedSpace.IsOpenImmersion (j.val ≫ i.val)),
      ⟨x, congrArg i.val.hom.base hx⟩, regular, eq⟩
  intro x
  rcases cover a b x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact localChart (inl a b) hA y
  · exact localChart (inr a b) hB y

/-- The boundary of a prescribed common open in a binary gluing remains
locally cut out by a cancellable coefficient. -/
theorem hasCancellableBoundary_common_open
    (l : U ⟶ A) (r : U ⟶ B)
    [hl : SheafedSpace.IsOpenImmersion l.val] [hr : SheafedSpace.IsOpenImmersion r.val]
    (fac : l ≫ inl a b = r ≫ inr a b)
    (hA : HasCancellableBoundary A ⟨Set.range l.val.hom.base, hl.base_open.isOpen_range⟩)
    (hB : HasCancellableBoundary B ⟨Set.range r.val.hom.base, hr.base_open.isOpen_range⟩) :
    HasCancellableBoundary (scheme a b) ⟨Set.range (l ≫ inl a b).val.hom.base,
      (inferInstance : SheafedSpace.IsOpenImmersion (l.val ≫ (inl a b).val)).base_open.isOpen_range⟩ := by
  have pre {T : PointedMonoidScheme.{u}} (i : T ⟶ scheme a b) [hi : SheafedSpace.IsOpenImmersion i.val]
      (j : U ⟶ T) :
      i.val.hom.base ⁻¹' Set.range (j ≫ i).val.hom.base = Set.range j.val.hom.base := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, hi.base_open.injective hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  apply hasCancellableBoundary a b
  · convert hA using 1
    exact SetLike.coe_injective (pre (inl a b) l)
  · convert hB using 1
    apply SetLike.coe_injective
    change (inr a b).val.hom.base ⁻¹' Set.range (l ≫ inl a b).val.hom.base = Set.range r.val.hom.base
    rw [show Set.range (l ≫ inl a b).val.hom.base =
      Set.range (r ≫ inr a b).val.hom.base from
        congrArg (fun m : U ⟶ scheme a b => Set.range m.val.hom.base) fac]
    exact pre (inr a b) r

end NagataVerification.PointedMonoidScheme.BinaryOpenGluing
