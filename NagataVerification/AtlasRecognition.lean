import NagataVerification.FiberProductsAndGluing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # Recognizing a scheme from compatible charts
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X Y : PointedMonoidScheme.{u}} {J : Type u} {U : J → PointedMonoidScheme.{u}}
variable (a : ∀ i, U i ⟶ X) (b : ∀ i, U i ⟶ Y)
variable [ha : ∀ i, SheafedSpace.IsOpenImmersion (a i).val] [hb : ∀ i, SheafedSpace.IsOpenImmersion (b i).val]

/-- A map that identifies corresponding charts is an isomorphism if their
overlap ranges agree. The inclusion that reflects membership suffices. -/
theorem isIso_of_matching_overlap_ranges (p : X ⟶ Y)
    (coverA : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (a i).val.hom.base)
    (coverB : ∀ y : Y.toSheafedSpace, ∃ i, y ∈ Set.range (b i).val.hom.base)
    (fac : ∀ i, a i ≫ p = b i)
    (overlap : ∀ i j, (b i).val.hom.base ⁻¹' Set.range (b j).val.hom.base ⊆
      (a i).val.hom.base ⁻¹' Set.range (a j).val.hom.base) : IsIso p := by
  have over (i : J) (z : (U i).toSheafedSpace) :
      p.val.hom.base ((a i).val.hom.base z) = (b i).val.hom.base z :=
    congrArg (fun f : U i ⟶ Y => f.val.hom.base z) (fac i)
  have inj : Function.Injective p.val.hom.base := by
    intro x y eq
    obtain ⟨i,x,rfl⟩ := coverA x
    obtain ⟨j,y,rfl⟩ := coverA y
    have eq' := (over i x).symm.trans (eq.trans (over j y))
    obtain ⟨z,hz⟩ := overlap i j (show (b i).val.hom.base x ∈ Set.range (b j).val.hom.base from ⟨y,eq'.symm⟩)
    have same := (over j z).symm.trans ((congrArg p.val.hom.base hz).trans eq)
    have hzy : z = y := (hb j).base_open.injective
      (same.trans (over j y))
    exact hz.symm.trans (congrArg (a j).val.hom.base hzy)
  have surj : Function.Surjective p.val.hom.base := by
    intro y
    obtain ⟨i,z,rfl⟩ := coverB y
    exact ⟨(a i).val.hom.base z,over i z⟩
  have openComp (i : J) : SheafedSpace.IsOpenImmersion ((a i).val ≫ p.val) := by
    change SheafedSpace.IsOpenImmersion (a i ≫ p).val
    rw [fac]
    infer_instance
  have hp : IsIso p.val := PointedMonoidSheafedSpace.isIso_of_chartwise_open
    (fun i => (U i).toSheafedSpace) (fun i => (a i).val) p.val coverA ⟨inj,surj⟩
  let e : X ≅ Y := isoOfSheafedSpaceIso (asIso p.val)
  have eq : e.hom = p := Subtype.ext rfl
  exact eq ▸ (inferInstanceAs (IsIso e.hom))

/-- A common system of pairwise overlap maps descends to a global chart
identification. Reflection of overlap membership gives its inverse. -/
theorem exists_iso_of_common_atlas
    (coverA : ∀ x : X.toSheafedSpace, ∃ i, x ∈ Set.range (a i).val.hom.base)
    (coverB : ∀ y : Y.toSheafedSpace, ∃ i, y ∈ Set.range (b i).val.hom.base)
    (overlap : ∀ i j, (b i).val.hom.base ⁻¹' Set.range (b j).val.hom.base ⊆
      (a i).val.hom.base ⁻¹' Set.range (a j).val.hom.base)
    (compat : ∀ i j, ∃ (P : PointedMonoidScheme.{u}) (l : P ⟶ U i) (r : P ⟶ U j),
      IsPullback l r (a i) (a j) ∧ l ≫ b i = r ≫ b j) :
    ∃ e : X ≅ Y, ∀ i, a i ≫ e.hom = b i := by
  have h (i j) : openBaseChangeFst (a i) (a j) ≫ b i =
      openBaseChangeSnd (a i) (a j) ≫ b j := by
    obtain ⟨P,l,r,sq,eq⟩ := compat i j
    let pb := openBaseChange_isPullback (a i) (a j)
    let lift := sq.lift _ _ pb.w
    calc
      _ = (lift ≫ l) ≫ b i := congrArg (· ≫ b i) (sq.lift_fst _ _ pb.w).symm
      _ = (lift ≫ r) ≫ b j := (Category.assoc _ _ _).trans
        ((congrArg (lift ≫ ·) eq).trans (Category.assoc _ _ _).symm)
      _ = _ := congrArg (· ≫ b j) (sq.lift_snd _ _ pb.w)
  obtain ⟨p,fac,_⟩ := existsUnique_openCover_desc a coverA b h
  have : IsIso p := isIso_of_matching_overlap_ranges a b p coverA coverB fac overlap
  exact ⟨asIso p,fac⟩

end NagataVerification.PointedMonoidScheme
