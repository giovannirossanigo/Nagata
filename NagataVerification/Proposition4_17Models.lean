import NagataVerification.Corollary4_10
import NagataVerification.Proposition4_9

set_option linter.style.header false

/-! # Proposition 4.17 — the schematic closure of the product of the graph extensions -/

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y S Z T K P V A B C Y₁ Y₂ V₁ V₂ : PointedMonoidScheme.{u}}

/-- A closed immersion into an open of the ambient represents the restriction
of its schematic closure to that open. -/
theorem isPullback_schematic_closure_on_open
    {l : K ⟶ Z} {k : Z ⟶ P} (dense : InjectiveOnSections l) (closed : IsClosedImmersion k)
    {w : V ⟶ P} [SheafedSpace.IsOpenImmersion w.val]
    {c : K ⟶ V} (hc : IsClosedImmersion c) (fac : l ≫ k = c ≫ w) : IsPullback l c k w := by
  let a := openBaseChangeFst k w
  let b := openBaseChangeSnd k w
  have sq := openBaseChange_isPullback k w
  have cb := closed.baseChange sq
  have : Mono b := cb.mono
  obtain ⟨m, ma, mb⟩ := sq.exists_lift l c fac
  have one : IsPullback (𝟙 _) m l a := IsPullback.of_horiz_isIso_mono ⟨by simpa using ma.symm⟩
  have two : IsPullback (𝟙 _) m c b := IsPullback.of_horiz_isIso_mono ⟨by simpa using mb.symm⟩
  have : IsIso m := (hc.baseChange two).isIso_of_injectiveOnSections (dense.restrict_open one)
  have aux : IsPullback m c b (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simpa using mb⟩
  simpa only [ma,Category.id_comp] using aux.paste_horiz sq

/-- If the second extension is closed in the product with the original source,
its base change to the first extension is already closed. Consequently the
common graph closure restricts to that entire product above the first open. -/
theorem binary_graph_inverseImage
    (f : X ⟶ S) (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) {fst : P ⟶ Y₁} {snd : P ⟶ Y₂}
    (ambient : IsPullback fst snd f₁ f₂) (i₁ : V₁ ⟶ Y₁) [SheafedSpace.IsOpenImmersion i₁.val]
    (i₂ : V₂ ⟶ Y₂) (ψ₁ : V₁ ⟶ X) (ψ₂ : V₂ ⟶ X) (over : i₁ ≫ f₁ = ψ₁ ≫ f)
    (g₂ : V₂ ⟶ pullback f f₂) (c₂ : IsClosedImmersion g₂)
    (g₂x : g₂ ≫ pullback.fst _ _ = ψ₂) (g₂y : g₂ ≫ pullback.snd _ _ = i₂)
    {a : K ⟶ V₁} {b : K ⟶ V₂} (source : IsPullback a b ψ₁ ψ₂)
    {l : K ⟶ Z} {k : Z ⟶ P} (dense : InjectiveOnSections l) (closed : IsClosedImmersion k)
    (left : l ≫ k ≫ fst = a ≫ i₁) (right : l ≫ k ≫ snd = b ≫ i₂) :
    IsPullback l a (k ≫ fst) i₁ := by
  let w := openBaseChangeFst fst i₁
  let y := openBaseChangeSnd fst i₁
  have top : IsPullback w y fst i₁ := openBaseChange_isPullback _ _
  have outer : IsPullback y (w ≫ snd) (ψ₁ ≫ f) f₂ := over ▸ (top.paste_horiz ambient.flip).flip
  obtain ⟨c, hc, ca, cb⟩ := closed_after_change_left ψ₁ (IsPullback.of_hasPullback f f₂)
    outer g₂ c₂ g₂x source.flip
  have fac : l ≫ k = c ≫ w := by
    apply ambient.hom_ext
    · rw [Category.assoc,left,Category.assoc,top.w,← Category.assoc,ca]
    · rw [Category.assoc,right,Category.assoc,cb,g₂y]
  have sq := isPullback_schematic_closure_on_open dense closed hc fac
  simpa only [ca] using sq.paste_vert top

/-- The closed common graph model with both proper projections and both
identified inverse images of the extension opens. -/
theorem exists_binary_graph_model
    (f : X ⟶ S) (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) (p₁ : IsProper f₁) (p₂ : IsProper f₂)
    (i₁ : V₁ ⟶ Y₁) [SheafedSpace.IsOpenImmersion i₁.val] (qc : IsQuasiCompact i₁)
    (i₂ : V₂ ⟶ Y₂) [SheafedSpace.IsOpenImmersion i₂.val]
    (ψ₁ : V₁ ⟶ X) (ψ₂ : V₂ ⟶ X) (proper₂ : IsProper ψ₂)
    (over₁ : i₁ ≫ f₁ = ψ₁ ≫ f) (over₂ : i₂ ≫ f₂ = ψ₂ ≫ f)
    (g₁ : V₁ ⟶ pullback f f₁) (c₁ : IsClosedImmersion g₁)
    (g₁x : g₁ ≫ pullback.fst _ _ = ψ₁) (g₁y : g₁ ≫ pullback.snd _ _ = i₁)
    (g₂ : V₂ ⟶ pullback f f₂) (c₂ : IsClosedImmersion g₂)
    (g₂x : g₂ ≫ pullback.fst _ _ = ψ₂) (g₂y : g₂ ≫ pullback.snd _ _ = i₂) :
    ∃ (H : PointedMonoidScheme.{u}) (l : pullback ψ₁ ψ₂ ⟶ H) (k : H ⟶ pullback f₁ f₂),
      IsSchematicImage (l ≫ k) l k ∧ IsSchematicallyDense l ∧
      IsProper (k ≫ pullback.fst f₁ f₂) ∧ IsProper (k ≫ pullback.snd f₁ f₂) ∧
      IsPullback l (pullback.fst ψ₁ ψ₂) (k ≫ pullback.fst f₁ f₂) i₁ ∧
      IsPullback l (pullback.snd ψ₁ ψ₂) (k ≫ pullback.snd f₁ f₂) i₂ := by
  let ambient := IsPullback.of_hasPullback f₁ f₂
  let source := IsPullback.of_hasPullback ψ₁ ψ₂
  let a := pullback.fst ψ₁ ψ₂
  let b := pullback.snd ψ₁ ψ₂
  let first := pullback.fst f₁ f₂
  let second := pullback.snd f₁ f₂
  have compat : (a ≫ i₁) ≫ f₁ = (b ≫ i₂) ≫ f₂ := by
    rw [Category.assoc,over₁,← Category.assoc,source.w,Category.assoc,← over₂,Category.assoc]
  let t := ambient.lift (a ≫ i₁) (b ≫ i₂) compat
  have tl : t ≫ first = a ≫ i₁ := ambient.lift_fst _ _ _
  have tr : t ≫ second = b ≫ i₂ := ambient.lift_snd _ _ _
  have p := p₂.baseChange ambient.flip
  have qc' := ((proper₂.baseChange source.flip).2.1.2.comp qc).of_comp_separated t first p.1 tl
  obtain ⟨H,l,k,img,dense⟩ := exists_schematicImage t qc'
  have left : l ≫ k ≫ first = a ≫ i₁ := by rw [← Category.assoc,img.fac,tl]
  have right : l ≫ k ≫ second = b ≫ i₂ := by rw [← Category.assoc,img.fac,tr]
  have sq₁ := binary_graph_inverseImage f f₁ f₂ ambient i₁ i₂ ψ₁ ψ₂ over₁ g₂ c₂ g₂x g₂y
    source dense img.closed left right
  have sq₂ := binary_graph_inverseImage f f₂ f₁ ambient.flip i₂ i₁ ψ₂ ψ₁ over₂ g₁ c₁ g₁x g₁y
    source.flip dense img.closed right left
  exact ⟨H,l,k,img.fac ▸ img,⟨(openPullback_properties sq₁).1,dense⟩,img.closed.isProper.comp p,
    img.closed.isProper.comp (p₁.baseChange ambient),sq₁,sq₂⟩

end NagataVerification.PointedMonoidScheme

namespace NagataVerification.PointedMonoidScheme

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X E F K G H A B Y : PointedMonoidScheme.{u}}

/-- The first projection from the graph comparison is an isomorphism over
the part of the first extension mapping into the second source chart. -/
theorem isPullback_binary_graph_over_open
    {p : H ⟶ Y} {l : K ⟶ H} {i : E ⟶ Y} {r : K ⟶ E}
    (overE : IsPullback l r p i) {s : K ⟶ F} {ψ : E ⟶ X} {φ : F ⟶ X}
    (overX : IsPullback r s ψ φ) {b : B ⟶ X} {j : B ⟶ F}
    (fixes : IsPullback j (𝟙 B) φ b) (a : G ⟶ E) (u : G ⟶ B) (fac : a ≫ ψ = u ≫ b) :
    ∃ t : G ⟶ H, IsPullback t (𝟙 G) p (a ≫ i) := by
  have w : a ≫ ψ = (u ≫ j) ≫ φ := by rw [fac,Category.assoc,fixes.w,Category.id_comp]
  obtain ⟨k, kr, ks⟩ := overX.exists_lift a (u ≫ j) w
  have inner : IsPullback k (𝟙 G) r a := by
    apply IsPullback.of_isLimit' ⟨by simpa using kr⟩
    apply PullbackCone.isLimitAux'
    intro c
    have c₂ : (c.fst ≫ s) ≫ φ = (c.snd ≫ u) ≫ b := by
      rw [Category.assoc,← overX.w,← Category.assoc,c.condition,Category.assoc,fac,Category.assoc]
    let m := fixes.lift _ _ c₂
    have mj : m ≫ j = _ := fixes.lift_fst _ _ c₂
    have mid : m ≫ 𝟙 B = _ := fixes.lift_snd _ _ c₂
    rw [Category.comp_id] at mid
    refine ⟨c.snd,?_,Category.comp_id _,?_⟩
    · change c.snd ≫ k = c.fst
      apply overX.hom_ext
      · rw [Category.assoc,kr,c.condition]
      · rw [Category.assoc,ks,← Category.assoc,← mid,mj]
    · intro n _ hn
      change n ≫ 𝟙 G = c.snd at hn
      exact (Category.comp_id n).symm.trans hn
  exact ⟨k ≫ l,inner.paste_horiz overE⟩

/-- An open represented by an arbitrary open immersion can be used with the
ordinary-open predicate for an isomorphism over its image. -/
theorem isIsoOver_range_of_pullback {p : H ⟶ Y} {a : A ⟶ Y}
    [ha : SheafedSpace.IsOpenImmersion a.val] {t : A ⟶ H} (sq : IsPullback t (𝟙 A) p a) :
    IsIsoOver p ⟨Set.range a.val.hom.base,ha.base_open.isOpen_range⟩ := by
  let W : Opens Y.toSheafedSpace := ⟨Set.range a.val.hom.base,ha.base_open.isOpen_range⟩
  obtain ⟨e, he⟩ := exists_open_iso_of_range a W rfl
  have eq : e.inv ≫ a = Y.ofRestrict W := by rw [← he]; simp
  exact ⟨e.inv ≫ t, eq ▸ (IsPullback.id_vert e.inv).paste_horiz sq⟩

end NagataVerification.PointedMonoidScheme
