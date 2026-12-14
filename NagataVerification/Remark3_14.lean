import NagataVerification.Proposition3_10
import NagataVerification.Theorem3_15

set_option linter.style.header false

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum
universe u
variable {X Y : PointedMonoidScheme.{u}}

/-- Uniqueness of valuative lifts is preserved by any base change. -/
theorem HasValuativeUniqueness.baseChange {T P : PointedMonoidScheme.{u}} {f : X ⟶ Y}
    {g : T ⟶ Y} {a : P ⟶ X} {b : P ⟶ T} (hf : HasValuativeUniqueness f)
    (sq : IsPullback a b f g) : HasValuativeUniqueness b := by
  intro R K _ _ e he l m hb hg
  apply sq.hom_ext
  · apply hf R K e he (l ≫ a) (m ≫ a)
    · rw [Category.assoc, sq.w, ← Category.assoc, hb, Category.assoc, ← sq.w,
        ← Category.assoc]
    · simpa only [Category.assoc] using congrArg (fun t => t ≫ a) hg
  · exact hb

/-- A valuative diagram lies over a single member of any open cover of the target. -/
theorem HasValuativeExistence.of_targetOpenCover {f : X ⟶ Y}
    (H : HoldsOnTargetOpenCover (@HasValuativeExistence) f) : HasValuativeExistence f := by
  intro R K _ _ e he b a w
  have : Nontrivial R := he.nontrivial
  obtain ⟨U,V,o,l,k,ho,hit,sq,hk⟩ := H (b.val.hom.base maximalPoint)
  obtain ⟨d,hd⟩ := affine_factors_open b o hit
  obtain ⟨c,hc,ck⟩ := sq.exists_lift a (affineMap e ≫ d) (by
    rw [Category.assoc,hd]; exact w)
  obtain ⟨v,hv,ve⟩ := hk R K e he d c ck
  refine ⟨v ≫ l,?_,?_⟩
  · rw [Category.assoc,sq.w,← Category.assoc,hv,hd]
  · rw [← Category.assoc,ve,hc]

/-- Two lifts can be compared on the same target open, chosen using the closed point. -/
theorem HasValuativeUniqueness.of_targetOpenCover {f : X ⟶ Y}
    (H : HoldsOnTargetOpenCover (@HasValuativeUniqueness) f) : HasValuativeUniqueness f := by
  intro R K _ _ e he a b base generic
  have : Nontrivial R := he.nontrivial
  obtain ⟨U,V,o,l,k,ho,hit,sq,hk⟩ := H ((a ≫ f).val.hom.base maximalPoint)
  obtain ⟨d,hd⟩ := affine_factors_open (a ≫ f) o hit
  obtain ⟨a',ha,ak⟩ := sq.exists_lift a d hd.symm
  obtain ⟨b',hb,bk⟩ := sq.exists_lift b d (base.symm.trans hd.symm)
  have eq : a' = b' := hk R K e he a' b' (ak.trans bk.symm) (sq.hom_ext
    (by simpa only [Category.assoc,ha,hb] using generic)
    (by simp only [Category.assoc,ak,bk]))
  rw [← ha,← hb,eq]

/-- Existence can be tested on any specified open cover and its pullbacks. -/
theorem valuativeExistence_iff_on_openCover {f : X ⟶ Y} {ι : Type*}
    (U V : ι → PointedMonoidScheme.{u}) (o : ∀ i, U i ⟶ Y)
    (l : ∀ i, V i ⟶ X) (k : ∀ i, V i ⟶ U i)
    (ho : ∀ i, SheafedSpace.IsOpenImmersion (o i).val)
    (cover : ∀ y, ∃ i, y ∈ Set.range (o i).val.hom.base)
    (sq : ∀ i, IsPullback (l i) (k i) f (o i)) :
    HasValuativeExistence f ↔ ∀ i, HasValuativeExistence (k i) := by
  refine ⟨fun h i => h.baseChange (sq i),fun h => .of_targetOpenCover ?_⟩
  intro y
  obtain ⟨i,hi⟩ := cover y
  exact ⟨U i,V i,o i,l i,k i,ho i,hi,sq i,h i⟩

/-- Uniqueness can be tested on the same arbitrary open cover. -/
theorem valuativeUniqueness_iff_on_openCover {f : X ⟶ Y} {ι : Type*}
    (U V : ι → PointedMonoidScheme.{u}) (o : ∀ i, U i ⟶ Y)
    (l : ∀ i, V i ⟶ X) (k : ∀ i, V i ⟶ U i)
    (ho : ∀ i, SheafedSpace.IsOpenImmersion (o i).val)
    (cover : ∀ y, ∃ i, y ∈ Set.range (o i).val.hom.base)
    (sq : ∀ i, IsPullback (l i) (k i) f (o i)) :
    HasValuativeUniqueness f ↔ ∀ i, HasValuativeUniqueness (k i) := by
  refine ⟨fun h i => h.baseChange (sq i),fun h => .of_targetOpenCover ?_⟩
  intro y
  obtain ⟨i,hi⟩ := cover y
  exact ⟨U i,V i,o i,l i,k i,ho i,hi,sq i,h i⟩

end NagataVerification.PointedMonoidScheme
