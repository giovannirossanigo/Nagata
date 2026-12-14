import NagataVerification.ProperGraph
import NagataVerification.Lemma2_34

set_option linter.style.header false

/-!
# Closed mixed diagonals in the separated gluing construction

Use the closed immersion defining the common schematic image inside the
product of the two strict transforms. This retains the scheme structure of
the mixed diagonal throughout the two changes of model.
-/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry
universe u
variable {X Y Z S : PointedMonoidScheme.{u}}

/-- A factorization of a closed immersion through a separated morphism has
closed first map. -/
theorem IsClosedImmersion.of_comp_separated {f : X ⟶ S} (hf : IsClosedImmersion f)
    (g : X ⟶ Y) (p : Y ⟶ S) (hp : IsSeparated p) (fac : g ≫ p = f) : IsClosedImmersion g := by
  subst f
  have proj := hf.baseChange (IsPullback.of_hasPullback (g ≫ p) p)
  simpa only [pullback.lift_snd] using (hp.isClosedImmersion_graph g).comp proj

/-- A map whose composite is separated is itself separated. The same affine
equality quotient tests both morphisms. -/
theorem isSeparated_of_comp {f : X ⟶ Y} {g : Y ⟶ S} (h : IsSeparated (f ≫ g)) : IsSeparated f := by
  apply HasClosedDiagonal.isSeparated
  intro A l r eq
  exact h.hasClosedDiagonal A l r (by simpa only [Category.assoc] using congrArg (· ≫ g) eq)

/-- Further changes of the two separated models preserve closedness of an
already closed common graph in their old product, whenever the new graph
maps to that graph over the base. -/
theorem closed_mixed_graph_after_refinement {A B H M : PointedMonoidScheme.{u}}
    (a : A ⟶ S) (b : B ⟶ S) (ha : IsSeparated a) (hb : IsSeparated b) (old : M ⟶ S)
    (p : pullback a b ⟶ M) (over : p ≫ old = pullback.snd a b ≫ b)
    (j : H ⟶ pullback a b) (closed : IsClosedImmersion (j ≫ p)) : IsClosedImmersion j := by
  have sep := (ha.baseChange (IsPullback.of_hasPullback a b)).comp hb
  exact closed.of_comp_separated j p (isSeparated_of_comp (over.symm ▸ sep)) rfl

private theorem compare_pullbacks {A B C D P Q : PointedMonoidScheme.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (d : D ⟶ C) {l : P ⟶ A} {r : P ⟶ D}
    {v : Q ⟶ B} {w : Q ⟶ D} (p : IsPullback l r (a ≫ b) d) (q : IsPullback v w b d) :
    ∃ m : P ⟶ Q, m ≫ v = l ≫ a ∧ m ≫ w = r ∧ IsPullback l m a v := by
  obtain ⟨m,mv,mw⟩ := q.exists_lift (l ≫ a) r (by rw [Category.assoc,p.w])
  exact ⟨m,mv,mw,(mw ▸ p : IsPullback l (m ≫ w) (a ≫ b) d).of_bot mv.symm q⟩

/-- Change the first factor of a product and pull back a closed subscheme
along the same change. It remains closed in the new product. -/
theorem closed_after_change_left {A B V P P' Q : PointedMonoidScheme.{u}}
    {f : A ⟶ S} {g : B ⟶ S} (q : V ⟶ A) {x : P ⟶ A} {y : P ⟶ B}
    (old : IsPullback x y f g) {x' : P' ⟶ V} {y' : P' ⟶ B}
    (new : IsPullback x' y' (q ≫ f) g) (z : Z ⟶ P) (hz : IsClosedImmersion z)
    {a : Z ⟶ A} (za : z ≫ x = a) {l : Q ⟶ Z} {r : Q ⟶ V} (base : IsPullback l r a q) :
    ∃ k : Q ⟶ P', IsClosedImmersion k ∧ k ≫ x' = r ∧ k ≫ y' = l ≫ z ≫ y := by
  subst a
  obtain ⟨m,mx,my,sq⟩ := compare_pullbacks q f g new old
  obtain ⟨k,km,kx,ks⟩ := compare_pullbacks z x q base sq.flip
  refine ⟨k,hz.baseChange ks,kx,?_⟩
  rw [← my,← Category.assoc,km,Category.assoc]

/-- The product of the two closed strict transforms over the original graph
closure is closed in the product of the two changed models. A closed common
refinement in this product therefore has a closed mixed diagonal. -/
theorem closed_mixed_graph_of_common_schematic_image
    {A B A' B' Z₁ Z₂ H U : PointedMonoidScheme.{u}}
    (f : A ⟶ S) (g : B ⟶ S) (q : A' ⟶ A) (r : B' ⟶ B)
    (z : Z ⟶ pullback f g) (hz : IsClosedImmersion z)
    (i₁ : Z₁ ⟶ pullback (z ≫ pullback.fst f g) q)
    (i₂ : Z₂ ⟶ pullback (z ≫ pullback.snd f g) r)
    (hi₁ : IsClosedImmersion i₁) (hi₂ : IsClosedImmersion i₂)
    (h : H ⟶ pullback (i₁ ≫ pullback.fst _ _) (i₂ ≫ pullback.fst _ _))
    (t : U ⟶ H) (img : IsSchematicImage (t ≫ h) t h) :
    ∃ k : H ⟶ pullback (q ≫ f) (r ≫ g), IsClosedImmersion k ∧
      k ≫ pullback.fst _ _ = h ≫ pullback.fst _ _ ≫ i₁ ≫ pullback.snd _ _ ∧
      k ≫ pullback.snd _ _ = h ≫ pullback.snd _ _ ≫ i₂ ≫ pullback.snd _ _ := by
  let x := z ≫ pullback.fst f g
  let y := z ≫ pullback.snd f g
  let a := i₁ ≫ pullback.fst x q
  let b := i₂ ≫ pullback.fst y r
  let a' := i₁ ≫ pullback.snd x q
  let p := IsPullback.of_hasPullback f g
  let p₁ := IsPullback.of_hasPullback (q ≫ f) g
  let p₂ := IsPullback.of_hasPullback (q ≫ f) (r ≫ g)
  obtain ⟨k₁,c₁,k₁a,k₁b⟩ := closed_after_change_left q p p₁ z hz rfl (IsPullback.of_hasPullback x q)
  let u := i₁ ≫ k₁
  have ua : u ≫ pullback.fst _ _ = a' := by rw [Category.assoc,k₁a]
  have ub : u ≫ pullback.snd _ _ = a ≫ y := by simp only [u,a,y,Category.assoc,k₁b]
  -- Change the first factor of the closed subscheme of the second chart product from Z to Z₁.
  let mid := IsPullback.of_hasPullback (a ≫ y) r
  obtain ⟨k₂,c₂,k₂a,k₂b⟩ := closed_after_change_left a (IsPullback.of_hasPullback y r)
    mid i₂ hi₂ rfl (IsPullback.of_hasPullback a b).flip
  -- Change the second model in the product with A' and take the closed common image.
  obtain ⟨k₃,c₃,k₃b,k₃a⟩ := closed_after_change_left r p₁.flip p₂.flip u (hi₁.comp c₁) ub mid
  refine ⟨h ≫ k₂ ≫ k₃,img.closed.comp (c₂.comp c₃),?_,?_⟩
  · simp only [Category.assoc,k₃a,ua,← Category.assoc k₂,k₂a,a']
    rfl
  · simp only [Category.assoc,k₃b,k₂b]
    rfl

/-- A congruence quotient presenting the coincidence locus on an affine test. -/
private def hasEqualityQuotient {A : PointedCommMonCat.{u}} (l r : affine A ⟶ X) : Prop :=
  ∃ (B : PointedCommMonCat.{u}) (k : A →*₀ B), Function.Surjective k ∧
    affineMap k ≫ l = affineMap k ≫ r ∧ ∀ (T : PointedMonoidScheme.{u}) (t : T ⟶ affine A),
      t ≫ l = t ≫ r → ∃! m : T ⟶ affine B, m ≫ affineMap k = t

private theorem hasEqualityQuotient.symm {A : PointedCommMonCat.{u}} {l r : affine A ⟶ X}
    (q : hasEqualityQuotient l r) : hasEqualityQuotient r l := by
  obtain ⟨B,k,hk,eq,univ⟩ := q
  exact ⟨B,k,hk,eq.symm,fun T t e => univ T t e.symm⟩

private theorem same_chart {A : PointedCommMonCat.{u}} (i : Y ⟶ X) [Mono i] (f : X ⟶ S)
    (sep : IsSeparated (i ≫ f)) (l r : affine A ⟶ Y) (eq : (l ≫ i) ≫ f = (r ≫ i) ≫ f) :
    hasEqualityQuotient (l ≫ i) (r ≫ i) := by
  obtain ⟨B,k,hk,he,h⟩ := sep.hasClosedDiagonal A l r (by simpa only [Category.assoc] using eq)
  exact ⟨B,k,hk,by rw [← Category.assoc,he,Category.assoc],fun T t e =>
    h T t ((cancel_mono i).mp (by simpa only [Category.assoc] using e))⟩

private theorem cross_chart {A : PointedCommMonCat.{u}} {U V H : PointedMonoidScheme.{u}}
    (f : X ⟶ S) {i : U ⟶ X} {j : V ⟶ X} {a : H ⟶ U} {b : H ⟶ V}
    (sq : IsPullback a b i j) (k : H ⟶ pullback (i ≫ f) (j ≫ f))
    (closed : IsClosedImmersion k) (ka : k ≫ pullback.fst _ _ = a) (kb : k ≫ pullback.snd _ _ = b)
    (l : affine A ⟶ U) (r : affine A ⟶ V) (eq : (l ≫ i) ≫ f = (r ≫ j) ≫ f) :
    hasEqualityQuotient (l ≫ i) (r ≫ j) := by
  let t := pullback.lift l r (by simpa only [Category.assoc] using eq : l ≫ i ≫ f = r ≫ j ≫ f)
  obtain ⟨B,v,h,z,w⟩ := closed.affine_test A t
  have u : h ≫ a = affineMap v ≫ l := by
    simpa only [Category.assoc,ka,t,pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) w.w
  have v' : h ≫ b = affineMap v ≫ r := by
    simpa only [Category.assoc,kb,t,pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) w.w
  have : Mono (affineMap v) := (affineMap_isClosedImmersion v z).mono
  refine ⟨B,v,z,?_,?_⟩
  · rw [← Category.assoc,← u,Category.assoc,sq.w,← Category.assoc,v',Category.assoc]
  · intro T d ed
    obtain ⟨m,ma,mb⟩ := sq.exists_lift (d ≫ l) (d ≫ r) (by simpa only [Category.assoc] using ed)
    have cut : m ≫ k = d ≫ t := by
      apply pullback.hom_ext
      · simp only [Category.assoc,ka,ma,t,pullback.lift_fst]
      · simp only [Category.assoc,kb,mb,t,pullback.lift_snd]
    obtain ⟨n,_,hn⟩ := w.exists_lift _ _ cut
    exact ⟨n,hn,fun n' h' => (cancel_mono (affineMap v)).mp (h'.trans hn.symm)⟩

/-- Two separated open pieces glue to a separated scheme if their actual
overlap embeds as a closed subscheme of their relative product. -/
theorem isSeparated_of_closed_overlap {U V H : PointedMonoidScheme.{u}}
    (f : X ⟶ S) (i : U ⟶ X) (j : V ⟶ X)
    [SheafedSpace.IsOpenImmersion i.val] [SheafedSpace.IsOpenImmersion j.val]
    (cover : ∀ x : X.toSheafedSpace, x ∈ Set.range i.val.hom.base ∨ x ∈ Set.range j.val.hom.base)
    (si : IsSeparated (i ≫ f)) (sj : IsSeparated (j ≫ f))
    {a : H ⟶ U} {b : H ⟶ V} (sq : IsPullback a b i j) (k : H ⟶ pullback (i ≫ f) (j ≫ f))
    (closed : IsClosedImmersion k) (ka : k ≫ pullback.fst _ _ = a) (kb : k ≫ pullback.snd _ _ = b) :
    IsSeparated f := by
  apply HasClosedDiagonal.isSeparated
  intro A l r eq
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    have id : affineMap (MonoidWithZeroHom.id A) = 𝟙 (affine A) := Subtype.ext PointedMonoidSpectrum.affineSheafedSpaceMap_id
    refine ⟨A,MonoidWithZeroHom.id A,Function.surjective_id,?_,?_⟩
    · rw [emptyAffine_hom_ext l r]
    · intro T t _
      exact ⟨t,by change t ≫ affineMap (MonoidWithZeroHom.id A) = t; rw [id,Category.comp_id],
        fun m h => by change m ≫ affineMap (MonoidWithZeroHom.id A) = t at h; simpa only [id,Category.comp_id] using h⟩
  | inr _ =>
    rcases cover (l.val.hom.base PointedMonoidSpectrum.maximalPoint) with hl | hl <;>
      rcases cover (r.val.hom.base PointedMonoidSpectrum.maximalPoint) with hr | hr
    · obtain ⟨l',rfl⟩ := affine_factors_open l i hl
      obtain ⟨r',rfl⟩ := affine_factors_open r i hr
      exact same_chart i f si l' r' eq
    · obtain ⟨l',rfl⟩ := affine_factors_open l i hl
      obtain ⟨r',rfl⟩ := affine_factors_open r j hr
      exact cross_chart f sq k closed ka kb l' r' eq
    · obtain ⟨l',rfl⟩ := affine_factors_open l j hl
      obtain ⟨r',rfl⟩ := affine_factors_open r i hr
      exact (cross_chart f sq k closed ka kb r' l' eq.symm).symm
    · obtain ⟨l',rfl⟩ := affine_factors_open l j hl
      obtain ⟨r',rfl⟩ := affine_factors_open r j hr
      exact same_chart j f sj l' r' eq

end NagataVerification.PointedMonoidScheme
