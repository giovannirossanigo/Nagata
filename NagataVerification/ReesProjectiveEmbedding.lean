import NagataVerification.Construction2_39MProj
import NagataVerification.GradedProjectiveQuotientOver
import NagataVerification.ProjectiveCompactificationMProj

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! # The projective embedding of a blowup on an affine base

The chosen generators give a surjective graded polynomial presentation of the
Rees monoid. The resulting closed immersion identifies the actual blowup with
a closed subscheme of projective space over the original coefficient monoid.
-/

namespace NagataVerification.ReesMonoid

open CategoryTheory Limits PointedMonoidScheme PointedMonoidSpectrum
universe u
variable {A : Type u} [CommMonoidWithZero A] (S : Set A)

private theorem eval_surjective {ι : Type u} (v : ι → Graded S)
    (generates : ∀ s : S, ∃ i, v i = gen S s) :
    Function.Surjective (PolynomialPointedMonoid.eval (constant S) v) := by
  let q := PolynomialPointedMonoid.eval (constant S) v
  have ex (n : ℕ) (x : Graded S) (h : (grading S).Homogeneous n x) : ∃ z, q z = x := by
    induction n generalizing x with
    | zero =>
      exact ⟨PolynomialPointedMonoid.coefficient A _ (evaluate S x),
        (PolynomialPointedMonoid.eval_coefficient _ _ _).trans ((homogeneous_zero_iff S).mp h)⟩
    | succ n ih =>
      by_cases hx : x = 0
      · exact ⟨0,(map_zero q).trans hx.symm⟩
      obtain ⟨s,y,hy,e⟩ := exists_generator_factor S hx (Nat.zero_lt_succ n) h
      obtain ⟨i,hi⟩ := generates s
      obtain ⟨z,hz⟩ := ih y (by simpa using hy)
      exact ⟨PolynomialPointedMonoid.var A i * z,by
        rw [map_mul,hz,show q (PolynomialPointedMonoid.var A i) = v i from
          PolynomialPointedMonoid.eval_var _ _ _,hi,← e]⟩
  intro x
  by_cases hx : x = 0
  · exact ⟨0,(map_zero q).trans hx.symm⟩
  exact ex ((grading S).degree ⟨x,hx⟩) x (fun _ => rfl)

/-- The polynomial monoid on exactly the chosen generators surjects onto
the Rees monoid as a graded coefficient algebra. -/
theorem polynomialPresentation :
    let q := PolynomialPointedMonoid.eval (constant S) (gen S)
    Function.Surjective q ∧ (HomogeneousPolynomial.grading A S).PreservesDegree (grading S) q := by
  dsimp only
  refine ⟨eval_surjective S (gen S) (fun s => ⟨s,rfl⟩),?_⟩
  apply HomogeneousPolynomial.preservesDegree_of_generators
  · intro a
    rw [PolynomialPointedMonoid.eval_coefficient]
    exact homogeneous_constant S a
  · intro i
    rw [PolynomialPointedMonoid.eval_var]
    exact homogeneous_gen S i

private theorem affine_comp {B C D : Type u} [CommMonoidWithZero B] [CommMonoidWithZero C]
    [CommMonoidWithZero D] (f : B →*₀ C) (g : C →*₀ D) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f := Subtype.ext (affineSheafedSpaceMap_comp f g)

/-- An affine-base blowup embeds into actual relative projective space with
homogeneous coordinates indexed by any generating family in degree one. -/
theorem exists_projective_embedding {ι : Type u} [Nonempty ι] (v : ι → Graded S)
    (deg : ∀ i, (grading S).Homogeneous 1 (v i)) (generates : ∀ s : S, ∃ i, v i = gen S s) :
    ∃ c : affineBaseBlowup S ⟶ ProjectiveSpace.relativeMProj ι (affine A),
      IsClosedImmersion c ∧ c ≫ ProjectiveSpace.mProjProjection ι (affine A) = affineBaseBlowupMap S := by
  let P := HomogeneousPolynomial.grading A ι
  let G := grading S
  let q := PolynomialPointedMonoid.eval (constant S) v
  have graded : P.PreservesDegree G q := by
    apply HomogeneousPolynomial.preservesDegree_of_generators
    · intro a
      change G.Homogeneous 0 (PolynomialPointedMonoid.eval _ v _)
      rw [PolynomialPointedMonoid.eval_coefficient]
      exact homogeneous_constant S a
    · intro i
      change G.Homogeneous 1 (PolynomialPointedMonoid.eval _ v _)
      rw [PolynomialPointedMonoid.eval_var]
      exact deg i
  obtain ⟨c,hc,over,_⟩ := P.mProj_closedImmersion_over G q graded (eval_surjective S v generates)
  obtain ⟨e,es,_⟩ := ProjectiveSpace.polynomialMProj_baseChange ι A
  let a := HomogeneousPolynomial.coefficientZeroPart A ι
  have coeff : (P.mapZeroPart G q graded).comp a = constantZeroPart S := by
    apply MonoidWithZeroHom.ext
    intro z
    apply Subtype.ext
    exact PolynomialPointedMonoid.eval_coefficient _ _ z
  let b := mProjBlowupIso S
  refine ⟨b.inv ≫ c ≫ e.hom,(isClosedImmersion_of_isIso b.inv).comp
    (hc.comp (isClosedImmersion_of_isIso e.hom)),?_⟩
  rw [Category.assoc,Category.assoc,es,← Category.assoc c,over]
  change b.inv ≫ ((G.mProjToBase ≫ affineMap (P.mapZeroPart G q graded)) ≫ affineMap a) = _
  rw [Category.assoc,← affine_comp,coeff]
  change b.inv ≫ projectiveProjection S = _
  rw [← mProjBlowupIso_over]
  exact b.inv_hom_id_assoc _

/-- The finite-type case of the local projectivity assertion in Lemma 4.4.
The extra zero coordinate also covers the case of an empty generating set. -/
theorem affineBaseBlowup_projective (h : S.Finite) :
    ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
      (c : affineBaseBlowup S ⟶ ProjectiveSpace.relativeMProj ι (affine A)),
      IsClosedImmersion c ∧ c ≫ ProjectiveSpace.mProjProjection ι (affine A) = affineBaseBlowupMap S := by
  classical
  let _ : Finite S := h
  let v : Option S → Graded S
    | none => 0
    | some s => gen S s
  have deg (i : Option S) : (grading S).Homogeneous 1 (v i) := by
    cases i with
    | none => exact (grading S).homogeneous_zero 1
    | some s => exact homogeneous_gen S s
  obtain ⟨c,hc,over⟩ := exists_projective_embedding S v deg (fun s => ⟨some s,rfl⟩)
  exact ⟨Option S,inferInstance,inferInstance,c,hc,over⟩

end NagataVerification.ReesMonoid

namespace NagataVerification.AffineBlowupCover

open CategoryTheory PointedMonoidScheme
universe u
variable {Y : PointedMonoidScheme.{u}} {I : IdealSheaf Y} (D : AffineBlowupCover I)

/-- On the affine open cover presenting a locally finitely generated ideal,
the global blowup factors as a closed immersion into relative projective space. -/
theorem locallyProjective (finite : ∀ i, (D.generators i).Finite) :
    HoldsOnTargetOpenCover
      (fun X V k => ∃ (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
        (c : X ⟶ ProjectiveSpace.relativeMProj ι V),
        IsClosedImmersion c ∧ c ≫ ProjectiveSpace.mProjProjection ι V = k) D.blowupMap := by
  intro y
  obtain ⟨i,hy⟩ := D.covers y
  obtain ⟨ι,hι,ne,c,closed,over⟩ := ReesMonoid.affineBaseBlowup_projective (D.generators i) (finite i)
  exact ⟨_,_,D.incl i,D.inclusion i,_,D.isOpen i,hy,D.isPullback i,ι,hι,ne,c,closed,over⟩

end NagataVerification.AffineBlowupCover
