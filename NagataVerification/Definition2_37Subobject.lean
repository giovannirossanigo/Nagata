import NagataVerification.Definition2_37
import Mathlib.CategoryTheory.Subobject.Basic

set_option linter.style.header false

/-! # Definition 2.37 — ideal sheaves as categorical subobjects

An action is given on sections, compatibly with restriction. A morphism of
actions is a morphism of the underlying sheaves commuting with the action.
Since zero acts by the base point, equivariance also preserves base points.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory TopologicalSpace Opposite
universe u
noncomputable section

/-- Sheaves of pointed sets with a unital action of the structure sheaf,
in which zero acts as the constant map to the base point. -/
structure PointedAction (X : PointedMonoidScheme.{u}) where
  sheaf : TopCat.Sheaf (Type u) X.toSheafedSpace.carrier
  base : ∀ U, sheaf.obj.obj U
  act : ∀ U, X.toSheafedSpace.presheaf.obj U → sheaf.obj.obj U → sheaf.obj.obj U
  one_act : ∀ U s, act U 1 s = s
  mul_act : ∀ U a b s, act U (a * b) s = act U a (act U b s)
  zero_act : ∀ U s, act U 0 s = base U
  res_act : ∀ {U V} (i : U ⟶ V) a s, sheaf.obj.map i (act U a s) =
    act V (X.toSheafedSpace.presheaf.map i a) (sheaf.obj.map i s)

namespace PointedAction

variable {X : PointedMonoidScheme.{u}} {M N P : PointedAction X}

theorem act_base (M : PointedAction X) (U) (a) : M.act U a (M.base U) = M.base U := by
  rw [← M.zero_act U (M.base U), ← M.mul_act, mul_zero]

theorem res_base (M : PointedAction X) {U V} (i : U ⟶ V) :
    M.sheaf.obj.map i (M.base U) = M.base V := by
  rw [← M.zero_act U (M.base U), M.res_act]
  exact (congrArg (fun a => M.act V a _) (map_zero (show X.toSheafedSpace.presheaf.obj U →*₀ X.toSheafedSpace.presheaf.obj V from X.toSheafedSpace.presheaf.map i))).trans
    (M.zero_act _ _)

/-- Equivariant maps of sheaves. -/
@[ext] structure Hom (M N : PointedAction X) where
  map : M.sheaf ⟶ N.sheaf
  map_act : ∀ U a s, map.hom.app U (M.act U a s) = N.act U a (map.hom.app U s)

instance : Category (PointedAction X) where
  Hom := Hom
  id M := ⟨𝟙 M.sheaf, fun _ _ _ => rfl⟩
  comp f g := ⟨f.map ≫ g.map, fun U a s => (congrArg (g.map.hom.app U) (f.map_act U a s)).trans
    (g.map_act U a _)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Every equivariant map preserves the distinguished section over each open. -/
theorem map_base (f : M ⟶ N) (U) : f.map.hom.app U (M.base U) = N.base U := by
  rw [← M.zero_act U (M.base U), f.map_act, N.zero_act]

@[ext] theorem hom_ext {f g : M ⟶ N}
    (h : ∀ U s, f.map.hom.app U s = g.map.hom.app U s) : f = g := by
  apply Hom.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ConcreteCategory.hom_ext _ _ (h U)

/-- The regular action on the structure sheaf. -/
noncomputable def regular (X : PointedMonoidScheme.{u}) : PointedAction X where
  sheaf := structureSheafTypes X
  base U := (0 : X.toSheafedSpace.presheaf.obj U)
  act U := (HMul.hMul : (X.toSheafedSpace.presheaf.obj U) →
    (X.toSheafedSpace.presheaf.obj U) → (X.toSheafedSpace.presheaf.obj U))
  one_act U := @one_mul (X.toSheafedSpace.presheaf.obj U) _
  mul_act U := @mul_assoc (X.toSheafedSpace.presheaf.obj U) _
  zero_act U := @zero_mul (X.toSheafedSpace.presheaf.obj U) _
  res_act {U V} i a b := map_mul (show X.toSheafedSpace.presheaf.obj U →*₀ X.toSheafedSpace.presheaf.obj V from X.toSheafedSpace.presheaf.map i) a b

/-- The action on the underlying sheaf of an ideal. -/
noncomputable def ofIdeal (I : IdealSheaf X) : PointedAction X where
  sheaf := I.sheaf
  base U := (0 : I.Sections U.unop)
  act U := I.action U.unop
  one_act U := I.action_one U.unop
  mul_act U := I.action_mul U.unop
  zero_act U := I.action_zero U.unop
  res_act i := I.action_restrict i.unop.le

/-- The inclusion of an ideal into the regular action. -/
noncomputable def inclusion (I : IdealSheaf X) : ofIdeal I ⟶ regular X :=
  ⟨I.inclusion, fun _ _ _ => rfl⟩

instance (I : IdealSheaf X) : Mono (inclusion I) where
  right_cancellation f g h := by
    apply hom_ext
    intro U s
    apply Subtype.ext
    exact congrArg (fun m => m.map.hom.app U s) h

end PointedAction
end
end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme.PointedAction

open CategoryTheory TopologicalSpace Opposite
universe u
noncomputable section
variable {X : PointedMonoidScheme.{u}} {M N : PointedAction X}

/-- Sectionwise pairs with the same image under an equivariant map. -/
private abbrev PairSection (f : M ⟶ N) (U) :=
  {p : M.sheaf.obj.obj U × M.sheaf.obj.obj U // f.map.hom.app U p.1 = f.map.hom.app U p.2}

private def pairRestrict (f : M ⟶ N) {U V} (i : U ⟶ V) (p : PairSection f U) : PairSection f V :=
  ⟨⟨M.sheaf.obj.map i p.val.1, M.sheaf.obj.map i p.val.2⟩, by
    rw [f.map.hom.naturality_apply, f.map.hom.naturality_apply, p.property]⟩

private def pairPresheaf (f : M ⟶ N) : TopCat.Presheaf (Type u) X.toSheafedSpace.carrier where
  obj := PairSection f
  map i := ↾(pairRestrict f i)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply Prod.ext <;> exact ConcreteCategory.congr_hom (M.sheaf.obj.map_id U) _
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    apply Prod.ext <;> exact ConcreteCategory.congr_hom (M.sheaf.obj.map_comp i j) _

private theorem pair_isSheaf (f : M ⟶ N) : (pairPresheaf f).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mpr
  intro ι U s hs
  obtain ⟨a, ha, hua⟩ := M.sheaf.existsUnique_gluing U (fun i => (s i).val.1)
    (fun i j => congrArg (fun p => p.val.1) (hs i j))
  obtain ⟨b, hb, hub⟩ := M.sheaf.existsUnique_gluing U (fun i => (s i).val.2)
    (fun i j => congrArg (fun p => p.val.2) (hs i j))
  have eq : f.map.hom.app _ a = f.map.hom.app _ b := by
    apply N.sheaf.eq_of_locally_eq U
    intro i
    rw [← f.map.hom.naturality_apply, ← f.map.hom.naturality_apply, ha i, hb i]
    exact (s i).property
  exact ⟨⟨(a,b), eq⟩, fun i => Subtype.ext (Prod.ext (ha i) (hb i)), fun t ht =>
    Subtype.ext (Prod.ext (hua _ (fun i => congrArg (fun p => p.val.1) (ht i)))
      (hub _ (fun i => congrArg (fun p => p.val.2) (ht i))))⟩

private def pairAction (f : M ⟶ N) : PointedAction X where
  sheaf := ⟨pairPresheaf f, pair_isSheaf f⟩
  base U := ⟨(M.base U, M.base U), rfl⟩
  act U a p := ⟨(M.act U a p.val.1, M.act U a p.val.2), by
    rw [f.map_act, f.map_act, p.property]⟩
  one_act U p := Subtype.ext (Prod.ext (M.one_act _ _) (M.one_act _ _))
  mul_act U a b p := Subtype.ext (Prod.ext (M.mul_act _ _ _ _) (M.mul_act _ _ _ _))
  zero_act U p := Subtype.ext (Prod.ext (M.zero_act _ _) (M.zero_act _ _))
  res_act i a p := Subtype.ext (Prod.ext (M.res_act i _ _) (M.res_act i _ _))

private def pairFst (f : M ⟶ N) : pairAction f ⟶ M :=
  ⟨⟨{ app _ := ↾fun p => p.val.1, naturality := fun _ _ _ => rfl }⟩, fun _ _ _ => rfl⟩

private def pairSnd (f : M ⟶ N) : pairAction f ⟶ M :=
  ⟨⟨{ app _ := ↾fun p => p.val.2, naturality := fun _ _ _ => rfl }⟩, fun _ _ _ => rfl⟩

/-- A monomorphism of pointed actions is sectionwise injective. Comparing the
two projections of its kernel pair avoids any choice of local generators. -/
theorem injective_of_mono (f : M ⟶ N) [Mono f] (U) : Function.Injective (f.map.hom.app U) := by
  have eq : pairFst f ≫ f = pairSnd f ≫ f := hom_ext (fun _ p => p.property)
  have hp : pairFst f = pairSnd f := (cancel_mono f).mp eq
  intro s t h
  exact congrArg (fun g => g.map.hom.app U (⟨(s,t), h⟩ : PairSection f U)) hp

end
end NagataVerification.PointedMonoidScheme.PointedAction

namespace NagataVerification.PointedMonoidScheme.PointedAction

open CategoryTheory TopologicalSpace Opposite
universe u
noncomputable section
variable {X : PointedMonoidScheme.{u}} {M N : PointedAction X}

/-- The image on sections of a monomorphic map to the structure sheaf.
Local lifts glue because a monomorphism is injective on overlaps. -/
def idealOfMono (f : M ⟶ regular X) [Mono f] : IdealSheaf X where
  sections U := {
    carrier := Set.range (f.map.hom.app (op U))
    smul_mem' := by
      rintro a _ ⟨s, rfl⟩
      exact ⟨M.act _ a s, f.map_act _ a s⟩ }
  zero_mem U := ⟨M.base _, map_base f _⟩
  restriction_mem h s := by
    rintro ⟨t, rfl⟩
    exact ⟨M.sheaf.obj.map (homOfLE h).op t, f.map.hom.naturality_apply _ t⟩
  locality U s h := by
    classical
    choose V sub mem lift hlift using h
    have cover : U ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩, mem _⟩
    have compat : TopCat.Presheaf.IsCompatible M.sheaf.obj V lift := by
      intro x y
      apply injective_of_mono f
      rw [f.map.hom.naturality_apply, f.map.hom.naturality_apply, hlift x, hlift y]
      change (X.toSheafedSpace.presheaf.map _)
        ((X.toSheafedSpace.presheaf.map _ ) s) =
          (X.toSheafedSpace.presheaf.map _) ((X.toSheafedSpace.presheaf.map _) s)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← X.toSheafedSpace.presheaf.map_comp, ← X.toSheafedSpace.presheaf.map_comp]
      rfl
    obtain ⟨t, ht, _⟩ := M.sheaf.existsUnique_gluing' V U (fun x => homOfLE (sub x)) cover lift compat
    refine ⟨t, (structureSheafTypes X).eq_of_locally_eq' V U (fun x => homOfLE (sub x)) cover _ s ?_⟩
    intro x
    exact (f.map.hom.naturality_apply _ t).symm.trans
      ((congrArg (f.map.hom.app _) (ht x)).trans (hlift x))

/-- A sectionwise factorization through a monomorphism is automatically a
unique morphism of sheaves with action. -/
private def rangeLift (f : M ⟶ regular X) (g : N ⟶ regular X) [Mono g]
    (h : ∀ U s, f.map.hom.app U s ∈ Set.range (g.map.hom.app U)) : M ⟶ N where
  map := ⟨{
    app := fun U => ↾fun s => (h U s).choose
    naturality := by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro s
      apply injective_of_mono g
      exact (h V (M.sheaf.obj.map i s)).choose_spec.trans
        ((f.map.hom.naturality_apply i s).trans
          (((congrArg ((regular X).sheaf.obj.map i) (h U s).choose_spec.symm).trans
            (g.map.hom.naturality_apply i _).symm))) }⟩
  map_act U a s := by
    apply injective_of_mono g
    exact (h U (M.act U a s)).choose_spec.trans
      ((f.map_act U a s).trans ((congrArg ((regular X).act U a) (h U s).choose_spec.symm).trans
        (g.map_act U a _).symm))

private theorem rangeLift_fac (f : M ⟶ regular X) (g : N ⟶ regular X) [Mono g]
    (h : ∀ U s, f.map.hom.app U s ∈ Set.range (g.map.hom.app U)) : rangeLift f g h ≫ g = f :=
  hom_ext fun U s => (h U s).choose_spec

/-- The order of subobjects is detected by containment of section ranges. -/
theorem subobject_le_iff (f : M ⟶ regular X) (g : N ⟶ regular X) [Mono f] [Mono g] :
    Subobject.mk f ≤ Subobject.mk g ↔ ∀ U s, f.map.hom.app U s ∈ Set.range (g.map.hom.app U) := by
  constructor
  · intro h U s
    exact ⟨(Subobject.ofMkLEMk f g h).map.hom.app U s,
      congrArg (fun k => k.map.hom.app U s) (Subobject.ofMkLEMk_comp h)⟩
  · intro h
    exact Subobject.mk_le_mk_of_comm (rangeLift f g h) (rangeLift_fac f g h)

/-- A sectionwise ideal determines a subobject in the category of pointed
actions on sheaves. -/
def toSubobject (I : IdealSheaf X) : Subobject (regular X) := Subobject.mk (inclusion I)

theorem toSubobject_le_iff (I J : IdealSheaf X) : toSubobject I ≤ toSubobject J ↔ I ≤ J := by
  rw [toSubobject, toSubobject, subobject_le_iff]
  constructor
  · intro h U s hs
    obtain ⟨t, ht⟩ := h (op U) ⟨s, hs⟩
    change t.val = s at ht
    exact ht ▸ t.property
  · intro h U s
    exact ⟨⟨s.val, h _ s.property⟩, rfl⟩

/-- Every categorical subobject is represented by the inclusion of the
ideal given by its sections. -/
theorem toSubobject_surjective : Function.Surjective (toSubobject (X := X)) := by
  intro S
  refine ⟨idealOfMono S.arrow, ?_⟩
  change Subobject.mk _ = S
  conv_rhs => rw [← Subobject.mk_arrow S]
  apply le_antisymm
  · exact (subobject_le_iff ..).mpr (fun _ s => s.property)
  · exact (subobject_le_iff ..).mpr (fun _ s => ⟨⟨_, ⟨s, rfl⟩⟩, rfl⟩)

/-- The paper's categorical definition agrees, as an ordered set, with the
sectionwise ideals used in localization, blowups, and schematic images. -/
def idealSheafOrderIsoSubobject (X : PointedMonoidScheme.{u}) :
    IdealSheaf X ≃o Subobject (regular X) where
  toEquiv := Equiv.ofBijective toSubobject ⟨fun I J eq => le_antisymm
    ((toSubobject_le_iff I J).mp eq.le) ((toSubobject_le_iff J I).mp eq.ge),
    toSubobject_surjective⟩
  map_rel_iff' := toSubobject_le_iff _ _

end
end NagataVerification.PointedMonoidScheme.PointedAction

namespace NagataVerification.PointedMonoidScheme.PointedAction

open CategoryTheory TopologicalSpace Opposite
universe u
noncomputable section
variable {X : PointedMonoidScheme.{u}} {M N : PointedAction X}

/-- The functor remembering the underlying sheaf of sets. -/
def forgetSheaf (X : PointedMonoidScheme.{u}) :
    PointedAction X ⥤ TopCat.Sheaf (Type u) X.toSheafedSpace.carrier where
  obj M := M.sheaf
  map f := f.map

/-- An equivariant isomorphism on underlying sheaves is already an
isomorphism of pointed actions. -/
def isoOfEquivariant (e : M.sheaf ≅ N.sheaf)
    (h : ∀ U a s, e.hom.hom.app U (M.act U a s) = N.act U a (e.hom.hom.app U s)) :
    M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun U a t => by
    let u := ((evaluation _ _).obj U).mapIso ((sheafToPresheaf _ _).mapIso e)
    have hi (t' : N.sheaf.obj.obj U) : e.hom.hom.app U (e.inv.hom.app U t') = t' :=
      congrArg (fun f => f.hom.app U t') e.inv_hom_id
    apply (ConcreteCategory.bijective_of_isIso u.hom).injective
    change e.hom.hom.app U (e.inv.hom.app U (N.act U a t)) =
      e.hom.hom.app U (M.act U a (e.inv.hom.app U t))
    rw [hi, h, hi]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- The rank-one criterion used in the blowup construction is precisely
isomorphism with the regular action in the bundled category. -/
theorem isFreeOfRankOne_iff_actionIso (I : IdealSheaf X) :
    I.IsFreeOfRankOne ↔ Nonempty (regular X ≅ ofIdeal I) := by
  constructor
  · rintro ⟨e, h⟩
    exact ⟨isoOfEquivariant e (fun U => h U.unop)⟩
  · rintro ⟨e⟩
    exact ⟨(forgetSheaf X).mapIso e, fun U => e.hom.map_act (op U)⟩

end
end NagataVerification.PointedMonoidScheme.PointedAction
