import NagataVerification.Proposition4_3
import NagataVerification.Remark3_11

set_option linter.style.header false

/-! # Binary compactification and the finite-cover reduction -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory AlgebraicGeometry TopologicalSpace PointedMonoidSpectrum
universe u
variable {X Y Z S : PointedMonoidScheme.{u}}

/-- Existence of a compactification over the fixed target. -/
def HasCompactification (f : X ⟶ S) : Prop :=
  ∃ (Y : PointedMonoidScheme.{u}) (j : X ⟶ Y) (p : Y ⟶ S),
    IsOpenImmersion j ∧ IsQuasiCompact j ∧ IsProper p ∧ j ≫ p = f

/-- Proposition 4.17 as a binary gluing statement over a fixed base. -/
def BinaryCompactification (S : PointedMonoidScheme.{u}) : Prop :=
  ∀ {T U V : PointedMonoidScheme.{u}} (g : T ⟶ S), IsSeparated g → OfFiniteType g →
    ∀ (a : U ⟶ T) (b : V ⟶ T), IsOpenImmersion a → IsOpenImmersion b →
    IsQuasiCompactScheme U → IsQuasiCompactScheme V →
    (∀ t : T.toSheafedSpace, t ∈ Set.range a.val.hom.base ∨ t ∈ Set.range b.val.hom.base) →
    HasCompactification (a ≫ g) → HasCompactification (b ≫ g) →
    ∃ (Y : PointedMonoidScheme.{u}) (j : T ⟶ Y) (p : Y ⟶ S),
      IsOpenImmersion j ∧ IsProper p ∧ j ≫ p = g

/-- The finite-cover induction in Theorem 4.18. Its only compactification
hypothesis is the binary gluing statement of Proposition 4.17. -/
theorem compactification_of_binary_compactification (f : X ⟶ S) (sep : IsSeparated f)
    (ft : OfFiniteType f) (c : IsQuasiCompactScheme S) (qs : IsQuasiSeparatedScheme S)
    (binary : BinaryCompactification S) : HasCompactification f := by
  classical
  obtain ⟨A,j,cover,hj,hcover⟩ := exists_finite_affine_cover Set.univ isOpen_univ (ft.2.source c)
  let U := fun t : Finset (Set.univ : Set X.toSheafedSpace) => ⋃ x ∈ t, Set.range (j x).val.hom.base
  have ho (t) : IsOpen (U t) := isOpen_iUnion fun x => isOpen_iUnion fun _ => (hj x).base_open.isOpen_range
  have hc (t) : IsCompact (U t) := t.isCompact_biUnion fun x _ => isCompact_range_affine (j x)
  have qsX := sep.isQuasiSeparated.source qs
  have ind (t) : ∀ {T : PointedMonoidScheme.{u}} (o : T ⟶ X), SheafedSpace.IsOpenImmersion o.val →
      Set.range o.val.hom.base = U t → HasCompactification (o ≫ f) := by
    induction t using Finset.induction_on with
    | empty =>
      intro T o _ eq
      have he : Set.range o.val.hom.base = ∅ := by simpa [U] using eq
      have e : IsEmpty T.toSheafedSpace := ⟨fun x => by
        have h : o.val.hom.base x ∈ Set.range o.val.hom.base := ⟨x,rfl⟩
        rw [he] at h
        exact h⟩
      exact ⟨T,𝟙 T,o ≫ f,inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 T.toSheafedSpace)),
        (isClosedImmersion_of_isIso (𝟙 T)).isQuasiCompact,isProper_of_empty_source _ e,Category.id_comp _⟩
    | insert x t hxt ih =>
      intro T o hOpen eq
      have ranges : Set.range o.val.hom.base = Set.range (j x).val.hom.base ∪ U t := by
        rw [eq]
        exact Finset.set_biUnion_insert _ _ _
      let V : Opens X.toSheafedSpace := ⟨U t,ho t⟩
      let b := X.ofRestrict V
      have br : Set.range b.val.hom.base = U t := Subtype.range_coe
      obtain ⟨l,hl,el⟩ := IsOpenImmersion.factor_through (j := o) (f := j x)
        (by rw [ranges]; exact Set.subset_union_left)
      obtain ⟨r,hr,er⟩ := IsOpenImmersion.factor_through (j := o) (f := b)
        (by rw [ranges,br]; exact Set.subset_union_right)
      have lc : HasCompactification (l ≫ o ≫ f) := by
        rw [← Category.assoc,el]
        obtain ⟨P,m,p,dm,cm,proper,mf⟩ := affine_compactification (j x ≫ f) (isAffine_affine _)
          ((IsOpenImmersion.locallyOfFiniteType _ (hj x)).comp ft.1) qs
        exact ⟨P,m,p,dm.1,cm,proper,mf⟩
      have rc : HasCompactification (r ≫ o ≫ f) := by
        rw [← Category.assoc,er]
        exact ih b inferInstance br
      have compactRange : IsCompact (Set.range o.val.hom.base) := eq ▸ hc _
      have oftype := ft.comp_quasiCompact_open o hOpen (qsX.isQuasiCompact_open o compactRange)
      have cv : IsQuasiCompactScheme (X.restrict V) := by
        rw [IsQuasiCompactScheme,(ofRestrict_isOpenImmersion X V).base_open.isEmbedding.isCompact_iff,
          Set.image_univ,br]
        exact hc t
      have covers (z : T.toSheafedSpace) : z ∈ Set.range l.val.hom.base ∨ z ∈ Set.range r.val.hom.base := by
        have h := ranges ▸ (Set.mem_range_self z : o.val.hom.base z ∈ Set.range o.val.hom.base)
        rcases h with ⟨y,hy⟩ | hy
        · exact Or.inl ⟨y,hOpen.base_open.injective
            ((congrArg (fun m : affine (A x) ⟶ X => m.val.hom.base y) el).trans hy)⟩
        · exact Or.inr ⟨⟨_,hy⟩,hOpen.base_open.injective
            (congrArg (fun m : X.restrict V ⟶ X => m.val.hom.base ⟨o.val.hom.base z,hy⟩) er)⟩
      obtain ⟨P,m,p,hm,hp,mf⟩ := binary (o ≫ f) ((isSeparated_of_mono o).comp sep)
        oftype l r hl hr affineSpectrum_isCompact cv covers lc rc
      have cT := oftype.2.source c
      have : SheafedSpace.IsOpenImmersion m.val := hm
      have cm := (hp.1.isQuasiSeparated.source qs).isQuasiCompact_open m
        (by rw [← Set.image_univ]; exact cT.image m.val.hom.base.hom.continuous)
      exact ⟨P,m,p,hm,cm,hp,mf⟩
  have idOpen : SheafedSpace.IsOpenImmersion (𝟙 X : X ⟶ X).val :=
    inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 X.toSheafedSpace))
  have eq : Set.range (𝟙 X : X ⟶ X).val.hom.base = U cover :=
    (show Set.range (id : X.toSheafedSpace → _) = _ from Set.range_id).trans hcover
  simpa only [Category.id_comp] using ind cover (𝟙 X) idOpen eq

end NagataVerification.PointedMonoidScheme
