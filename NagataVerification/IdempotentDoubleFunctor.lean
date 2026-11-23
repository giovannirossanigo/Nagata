import NagataVerification.Theorem3_6Counterexample
import NagataVerification.IdempotentDoubleRealization
import NagataVerification.RealizationPullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Proper

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # The actual realization of the nonaffine idempotent overlap -/

namespace NagataVerification.PointedMonoidScheme.IdempotentDouble

open CategoryTheory Limits AlgebraicGeometry PointedMonoidSpectrum Realization
private abbrev P := PointedCommMonCat.of
  (PointedCommMonCat.fieldOne.{0} × PointedCommMonCat.fieldOne.{0})
private noncomputable abbrev openι := (affine P).ofRestrict idempotentOverlap

private theorem support_toAffine (k : Type) [CommRing k] {A : PointedCommMonCat.{0}}
    (y : realize k (affine A)) : center k (toAffine k A y) = support k y := by
  obtain ⟨i,x,rfl⟩ := chart_cover k y
  rw [← Scheme.Hom.comp_apply,toAffine_chart,support_chart,center_naturality]

/-- The inverse image of the actual realized overlap under the affine coordinate
identification is the closed-and-open copy of the first two components. -/
theorem realized_overlap_range (k : Type) [CommRing k] :
    Set.range (realizeMap k openι) = (toAffine k P) ⁻¹'
      Set.range (Spec.map (CommRingCat.ofHom (restrictPair k).toRingHom)) := by
  ext y
  rw [realizeMap_range_iff]
  change support k y ∈ Set.range (Subtype.val : idempotentOverlap → PointedMonoidSpectrum P) ↔ _
  rw [Subtype.range_coe]
  change support k y ∈ idempotentOverlap ↔ toAffine k P y ∈
    Set.range (PrimeSpectrum.comap (restrictPair k).toRingHom)
  rw [← support_toAffine,range_restrictPair]
  rfl

theorem realized_overlap_closed (k : Type) [CommRing k] :
    AlgebraicGeometry.IsClosedImmersion (realizeMap k openι) := by
  have := realizeMap_isOpenImmersion k openι
  apply AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion
  rw [realized_overlap_range]
  exact (restrictPair_isClosedImmersion k).isClosedEmbedding.isClosed_range.preimage
    (toAffine k P).continuous

/-- Realization over any coefficient ring takes an open immersion of a
nonaffine pointed scheme into an affine pointed scheme to a closed immersion. -/
theorem exists_nonaffine_open_realized_closed (k : Type) [CommRing k] :
    ∃ (A : PointedCommMonCat.{0}) (U : TopologicalSpace.Opens (affine A).toSheafedSpace),
      ¬ IsAffine ((affine A).restrict U) ∧
      AlgebraicGeometry.IsClosedImmersion (realizeMap k ((affine A).ofRestrict U)) :=
  ⟨P,idempotentOverlap,idempotentOverlap_not_affine,realized_overlap_closed k⟩

/-- Scheme-theoretic closed immersions of pointed schemes are not reflected
by realization, even on open immersions into an affine. -/
theorem exists_realized_closed_not_closed (k : Type) [CommRing k] :
    ∃ (X S : PointedMonoidScheme.{0}) (j : X ⟶ S), IsOpenImmersion j ∧
      ¬ PointedMonoidScheme.IsClosedImmersion j ∧
      AlgebraicGeometry.IsClosedImmersion (realizeMap k j) := by
  refine ⟨_,_,openι,inferInstanceAs (SheafedSpace.IsOpenImmersion openι.val),?_,realized_overlap_closed k⟩
  intro hc
  obtain ⟨A,_,l,_,sq⟩ := hc.affine_test P (𝟙 _)
  have : IsIso l := sq.isIso_fst_of_isIso
  exact idempotentOverlap_not_affine ⟨A,⟨asIso l⟩⟩

private theorem pushout_of_two_open_charts {P T W : Scheme.{0}}
    (l r : P ⟶ T) [AlgebraicGeometry.IsOpenImmersion l] [AlgebraicGeometry.IsOpenImmersion r]
    (p : W ⟶ P) (square : IsPullback p p l r) (cover : ∀ t : T,
      t ∈ Set.range l ∨ t ∈ Set.range r) : IsPushout p p l r := by
  classical
  let j : Bool → (P ⟶ T) | false => l | true => r
  let U : T.OpenCover := {
    I₀ := Bool, X _ := P, f := j
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      constructor
      · intro t
        rcases cover t with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact ⟨false,x,hx⟩
        · exact ⟨true,x,hx⟩
      · rintro (_ | _) <;> dsimp [j] <;> infer_instance }
  apply IsPushout.of_isColimit' ⟨square.w⟩
  apply PushoutCocone.isColimitAux'
  intro c
  let f : (i : U.I₀) → U.X i ⟶ c.pt | false => c.inl | true => c.inr
  have comp (i i' : U.I₀) : pullback.fst (U.f i) (U.f i') ≫ f i =
      pullback.snd (U.f i) (U.f i') ≫ f i' := by
    cases i <;> cases i'
    · exact congrArg (· ≫ c.inl) (fst_eq_snd_of_mono_eq l)
    · apply (cancel_epi square.isoPullback.hom).mp
      change square.isoPullback.hom ≫ pullback.fst l r ≫ c.inl =
        square.isoPullback.hom ≫ pullback.snd l r ≫ c.inr
      simpa only [← Category.assoc,square.isoPullback_hom_fst,square.isoPullback_hom_snd]
        using c.condition
    · apply (cancel_epi square.flip.isoPullback.hom).mp
      change square.flip.isoPullback.hom ≫ pullback.fst r l ≫ c.inr =
        square.flip.isoPullback.hom ≫ pullback.snd r l ≫ c.inl
      simpa only [← Category.assoc,square.flip.isoPullback_hom_fst,square.flip.isoPullback_hom_snd]
        using c.condition.symm
    · exact congrArg (· ≫ c.inr) (fst_eq_snd_of_mono_eq r)
  let m := U.glueMorphisms f comp
  have ml : l ≫ m = c.inl := U.ι_glueMorphisms f comp false
  have mr : r ≫ m = c.inr := U.ι_glueMorphisms f comp true
  refine ⟨m,ml,mr,?_⟩
  intro n nl nr
  apply U.hom_ext
  rintro (_ | _)
  · exact nl.trans ml.symm
  · exact nr.trans mr.symm

private theorem realized_double_isPushout (k : Type) [CommRing k] :
    IsPushout (realizeMap k openι) (realizeMap k openι)
      (realizeMap k (OpenDouble.chart openι false)) (realizeMap k (OpenDouble.chart openι true)) := by
  let l := OpenDouble.chart openι false
  let r := OpenDouble.chart openι true
  have := realizeMap_isOpenImmersion k l
  have := realizeMap_isOpenImmersion k r
  apply pushout_of_two_open_charts (realizeMap k l) (realizeMap k r) _
    (realizeMap_openPullback k (OpenDouble.overlap openι))
  intro z
  obtain ⟨i,x,h⟩ := OpenDouble.cover openι (support k z)
  cases i
  · exact Or.inl ((realizeMap_range_iff k l z).mpr ⟨x,h⟩)
  · exact Or.inr ((realizeMap_range_iff k r z).mpr ⟨x,h⟩)

/-- The actual k-realization of the fold of the pointed idempotent double
is finite, hence separated, over its realized target. -/
theorem realized_fold_finite (k : Type) [CommRing k] :
    AlgebraicGeometry.IsFinite (realizeMap k (OpenDouble.fold openι)) := by
  let a := realizeMap k openι
  let L := realizeMap k (OpenDouble.chart openι false)
  let R := realizeMap k (OpenDouble.chart openι true)
  let F := realizeMap k (OpenDouble.fold openι)
  let B := Spec.map (CommRingCat.ofHom (restrictPair k).toRingHom)
  have := toAffine_isIso k P
  let e := asIso (toAffine k P)
  have := realizeMap_isOpenImmersion k openι
  have : AlgebraicGeometry.IsOpenImmersion B := restrictPair_isOpenImmersion k
  have ranges : Set.range (a ≫ e.hom) = Set.range B := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact (Set.ext_iff.mp (realized_overlap_range k) (a v)).mp ⟨v,rfl⟩
    · intro hz
      have ret : e.hom (e.inv z) = z := by
        change (e.inv ≫ e.hom) z = z
        rw [e.inv_hom_id]; rfl
      have : e.inv z ∈ Set.range a := (Set.ext_iff.mp (realized_overlap_range k) (e.inv z)).mpr
        (show e.hom (e.inv z) ∈ Set.range B from by rw [ret]; exact hz)
      obtain ⟨v,hv⟩ := this
      exact ⟨v,(congrArg e.hom hv).trans ret⟩
  let v := AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (a ≫ e.hom) B ranges
  have vf : v.hom ≫ B = a ≫ e.hom :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  obtain ⟨T,j₁,j₂,g,H,_,_,j₁g,j₂g,hg⟩ := finite_realized_double k
  change IsPushout B B j₁ j₂ at H
  have h₁ : IsPushout a a L R := realized_double_isPushout k
  have h₂ : IsPushout a a (e.hom ≫ j₁) (e.hom ≫ j₂) :=
    H.of_iso' v e e (Iso.refl _) vf vf (by simp) (by simp)
  letI := h₁.hasPushout
  let q := h₁.isoPushout ≪≫ h₂.isoPushout.symm
  have q₁ : L ≫ q.hom = e.hom ≫ j₁ := by
    change L ≫ h₁.isoPushout.hom ≫ h₂.isoPushout.inv = _
    rw [← Category.assoc,h₁.inl_isoPushout_hom,h₂.inl_isoPushout_inv]
  have q₂ : R ≫ q.hom = e.hom ≫ j₂ := by
    change R ≫ h₁.isoPushout.hom ≫ h₂.isoPushout.inv = _
    rw [← Category.assoc,h₁.inr_isoPushout_hom,h₂.inr_isoPushout_inv]
  have chart (i : Bool) : realizeMap k (OpenDouble.chart openι i) ≫ F = 𝟙 _ := by
    change (functor k).map _ ≫ (functor k).map _ = _
    rw [← (functor k).map_comp,OpenDouble.chart_fold]
    exact (functor k).map_id _
  have gf : F = q.hom ≫ g ≫ e.inv := by
    apply h₁.hom_ext
    · rw [← Category.assoc,q₁,Category.assoc,← Category.assoc j₁ g,j₁g,Category.id_comp,
        e.hom_inv_id]
      exact chart false
    · rw [← Category.assoc,q₂,Category.assoc,← Category.assoc j₂ g,j₂g,Category.id_comp,
        e.hom_inv_id]
      exact chart true
  change AlgebraicGeometry.IsFinite F
  rw [gf]
  infer_instance

/-- Separation does not descend from the k-realization, even when the
realized morphism is finite. -/
theorem exists_nonseparated_realized_finite (k : Type) [CommRing k] :
    ∃ (X S : PointedMonoidScheme.{0}) (f : X ⟶ S),
      OfFiniteType f ∧ PointedMonoidScheme.IsQuasiSeparated f ∧
      ¬ PointedMonoidScheme.IsSeparated f ∧ AlgebraicGeometry.IsFinite (realizeMap k f) := by
  obtain ⟨ft,qs,_,_,ns⟩ := idempotent_double_properties
  exact ⟨_,_,_,ft,qs,ns,realized_fold_finite k⟩

/-- Both schemes in the counterexample have finite type over the absolute
base. The morphism has unique monoid-valuative lifts, fails properness for
the congruence-space definition, and has finite ordinary realization. -/
theorem exists_absolute_finite_type_counterexample (k : Type) [CommRing k] :
    ∃ (X S : PointedMonoidScheme.{0}) (f : X ⟶ S) (s : S ⟶ affine PointedCommMonCat.fieldOne.{0}),
      OfFiniteType s ∧ OfFiniteType (f ≫ s) ∧ OfFiniteType f ∧
      HasValuativeExistence f ∧ HasValuativeUniqueness f ∧ ¬ PointedMonoidScheme.IsProper f ∧
      AlgebraicGeometry.IsFinite (realizeMap k f) ∧ AlgebraicGeometry.IsProper (realizeMap k f) := by
  let F₁ := PointedCommMonCat.fieldOne.{0}
  let h : F₁ →*₀ P := (default : PointedCommMonCat.fieldOne.{0} ⟶ P)
  let s := affineMap h
  have : Finite F₁ := inferInstanceAs (Finite (Option PUnit))
  have : Finite P := inferInstanceAs (Finite (F₁ × F₁))
  have : Finite (PointedMonoidSpectrum P) := Finite.of_injective
    (fun p : PointedMonoidSpectrum P => (p.asIdeal : Set P))
    (fun _ _ e => PointedMonoidSpectrum.ext (SetLike.coe_injective e))
  have : Finite (affine P).toSheafedSpace := inferInstanceAs (Finite (PointedMonoidSpectrum P))
  have fs : OfFiniteType s := by
    refine ⟨?_,fun _ _ _ => (Set.toFinite _).isCompact⟩
    intro x
    have fh : MonoidFiniteType h := (monoidFiniteType_iff_finite_set h).mpr
      ⟨Set.univ,Set.finite_univ,by simp⟩
    exact ⟨F₁,P,𝟙 _,𝟙 _,h,
      inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine P).toSheafedSpace)),
      inferInstanceAs (SheafedSpace.IsOpenImmersion (𝟙 (affine F₁).toSheafedSpace)),
      ⟨x,rfl⟩,(Category.id_comp s).trans (Category.comp_id s).symm,fh⟩
  obtain ⟨ft,_,ex,un,ns⟩ := idempotent_double_properties
  have hfin := realized_fold_finite k
  exact ⟨_,_,_,s,fs,ft.comp fs,ft,ex,un,fun hp => ns hp.1,hfin,inferInstance⟩

end NagataVerification.PointedMonoidScheme.IdempotentDouble
