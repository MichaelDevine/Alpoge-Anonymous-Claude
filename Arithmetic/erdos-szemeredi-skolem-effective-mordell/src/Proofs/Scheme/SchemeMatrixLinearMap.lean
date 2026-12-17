module

public import Proofs.Matrix.MatrixDetRingHom17

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct CartesianMonoidalCategory
  MonObj GrpObj

open AuxNs6036 (aux_sym_3936 schemeDef_53)

variable {Y : Scheme.{0}}

private def ringHomDef_45 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y, V) →+* ℂ :=
  (p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private lemma eq_of_scheme_lem_366 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y, V)) : aux_sym_3936 p V s = ringHomDef_45 p V h s := by
  simp only [AuxNs6036.aux_sym_3936, h, ↓reduceDIte, ringHomDef_45, CommRingCat.hom_comp,
    RingHom.comp_apply]

private lemma eq_of_scheme_lem_292 (p : Spec (.of ℂ) ⟶ Y) {V V' : Y.Opens} (hle : V' ≤ V)
    (h : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(Y, V)) :
    aux_sym_3936 p V' (Y.presheaf.map (homOfLE hle).op s) = aux_sym_3936 p V s := by
  have h' : ⊤ ≤ p ⁻¹ᵁ V := h.trans (p.preimage_mono hle)
  rw [eq_of_scheme_lem_366 p V' h, eq_of_scheme_lem_366 p V h', ringHomDef_45, ringHomDef_45,
    ← Scheme.Hom.map_appLE p h (homOfLE hle).op]
  rfl

private lemma eq_of_scheme_complex_lem {Y' : Scheme.{0}} (p : Spec (.of ℂ) ⟶ Y') (f : Y' ⟶ Y)
    (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    aux_sym_3936 p (f ⁻¹ᵁ V) (f.app V s) = aux_sym_3936 (p ≫ f) V s := by
  rw [eq_of_scheme_lem_366 p (f ⁻¹ᵁ V) h, eq_of_scheme_lem_366 (p ≫ f) V h]
  exact (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s)
    (Scheme.Hom.comp_appLE p f V ⊤ h)).symm

private lemma scheme_eq_of_complex_lem_2 {R : CommRingCat.{0}} (φ : R ⟶ .of ℂ) (x : Γ(Spec R, ⊤)) :
    aux_sym_3936 (Spec.map φ) ⊤ x = φ ((Scheme.ΓSpecIso R).hom x) := by
  have h : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  rw [eq_of_scheme_lem_366 _ _ h, ringHomDef_45]
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)

private lemma iff_of_scheme_complex_lem (p : Spec (.of ℂ) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y, V)) : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen r ↔ aux_sym_3936 p V r ≠ 0 := by
  have e : p ⁻¹ᵁ Y.basicOpen r = (Spec (.of ℂ)).basicOpen (p.appLE V ⊤ h r) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  rw [e, eq_of_scheme_lem_366 p V h, ringHomDef_45, CommRingCat.hom_comp, RingHom.comp_apply]
  constructor
  · intro hx h0
    have hz : p.appLE V ⊤ h r = 0 := by
      apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    rw [hz, Scheme.basicOpen_zero] at hx
    exact (hx (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)).elim
  · intro h0
    have hu : IsUnit (p.appLE V ⊤ h r) := by
      have : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom
          (p.appLE V ⊤ h r))) := (isUnit_iff_ne_zero.mpr h0).map _
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu]

private lemma aux_eq_lem_7723 (p : Spec (.of ℂ) ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ p ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (ringHomDef_45 p W h)) ≫ hW.fromSpec = p := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [ringHomDef_45, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, e, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {F : Type} [Field F]

private def schemeDef_131 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    CommRingCat.of F ⟶ Γ(A.toOver.left, W) :=
  Spec.preimage (hW.fromSpec ≫ A.toOver.hom)

private def auxDef_208 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (_ : IsAffineOpen W) :
    Type :=
  Γ(A.toOver.left, W)

private instance h_step_41459 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : CommRing (auxDef_208 A hW) :=
  inferInstanceAs (CommRing Γ(A.toOver.left, W))

private instance h_step_35714 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Algebra F (auxDef_208 A hW) :=
  (schemeDef_131 A hW).hom.toAlgebra

private def aux_sym_7565 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Spec (.of (auxDef_208 A hW)) ⟶ A.toOver.left :=
  hW.fromSpec

private lemma scheme_alg_hom_eq_lem_2 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    aux_sym_7565 A hW ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap F (auxDef_208 A hW))) :=
  (Spec.map_preimage (hW.fromSpec ≫ A.toOver.hom)).symm

private def aux_sym_6692 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    auxDef_208 A hW →+* ℂ :=
  ringHomDef_45 p.left W h

private lemma scheme_eq_of_ring_hom_complex_lem (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (aux_sym_6692 A hW p h)) ≫ aux_sym_7565 A hW = p.left :=
  aux_eq_lem_7723 p.left hW h

private lemma alg_hom_eq_of_ring_hom_complex_lem (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    (aux_sym_6692 A hW p h).comp (algebraMap F (auxDef_208 A hW)) = emb := by
  have e : Spec.map (CommRingCat.ofHom ((aux_sym_6692 A hW p h).comp (algebraMap F (auxDef_208 A hW)))) =
      Spec.map (CommRingCat.ofHom emb) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← scheme_alg_hom_eq_lem_2, ← Category.assoc,
      scheme_eq_of_ring_hom_complex_lem, Over.w p]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private abbrev schemeAlgHomDef_9 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (auxDef_208 A hW ⊗[F] auxDef_208 A hW))))

private lemma scheme_ring_hom_lem_2 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      auxDef_208 A hW →+* auxDef_208 A hW ⊗[F] auxDef_208 A hW)) ≫ aux_sym_7565 A hW) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (auxDef_208 A hW ⊗[F] auxDef_208 A hW))) := by
  rw [Category.assoc, scheme_alg_hom_eq_lem_2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private lemma scheme_alg_hom_lem_5 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      auxDef_208 A hW →ₐ[F] auxDef_208 A hW ⊗[F] auxDef_208 A hW).toRingHom) ≫ aux_sym_7565 A hW) ≫
      A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (auxDef_208 A hW ⊗[F] auxDef_208 A hW))) := by
  rw [Category.assoc, scheme_alg_hom_eq_lem_2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private def auxDef_4687 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    schemeAlgHomDef_9 A hW ⟶ A.toOver :=
  Over.homMk _ (scheme_ring_hom_lem_2 A hW)

private def auxDef_9250 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    schemeAlgHomDef_9 A hW ⟶ A.toOver :=
  Over.homMk _ (scheme_alg_hom_lem_5 A hW)

private def auxDef_14098 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    schemeAlgHomDef_9 A hW ⟶ A.toOver :=
  lift (auxDef_9250 A hW) (auxDef_4687 A hW ≫ ι) ≫ μ

private def ringHomAlgHomComplexDef (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    letI := emb.toAlgebra
    auxDef_208 A hW →ₐ[F] ℂ :=
  letI := emb.toAlgebra
  { aux_sym_6692 A hW p h with
    commutes' := fun c => RingHom.congr_fun (alg_hom_eq_of_ring_hom_complex_lem A hW p h) c }

private def ringHomComplexDef_46 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : schemeDef_53 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    auxDef_208 A hW ⊗[F] auxDef_208 A hW →+* ℂ :=
  letI := emb.toAlgebra
  (Algebra.TensorProduct.productMap (ringHomAlgHomComplexDef A hW p hp) (ringHomAlgHomComplexDef A hW q hq)).toRingHom

private lemma eq_of_ring_hom_complex_lem_64 (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : schemeDef_53 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a c : auxDef_208 A hW) :
    ringHomComplexDef_46 A hW p hp q hq (a ⊗ₜ c) = aux_sym_6692 A hW p hp a * aux_sym_6692 A hW q hq c :=
  rfl

private lemma alg_hom_eq_of_ring_hom_complex_lem_5 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : schemeDef_53 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    (ringHomComplexDef_46 A hW p hp q hq).comp (algebraMap F (auxDef_208 A hW ⊗[F] auxDef_208 A hW)) = emb := by
  let := emb.toAlgebra
  exact RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (ringHomAlgHomComplexDef A hW p hp) (ringHomAlgHomComplexDef A hW q hq)).commutes x

private lemma scheme_alg_hom_of_ring_hom_lem_2 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : schemeDef_53 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (ringHomComplexDef_46 A hW p hp q hq)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (auxDef_208 A hW ⊗[F] auxDef_208 A hW))) =
      Spec.map (CommRingCat.ofHom emb) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, alg_hom_eq_of_ring_hom_complex_lem_5]

private def schemeRingHomComplexDef (A : AuxNs6036 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : schemeDef_53 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) : schemeDef_53 emb ⟶ schemeAlgHomDef_9 A hW :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ringHomComplexDef_46 A hW p hp q hq))) (scheme_alg_hom_of_ring_hom_lem_2 A hW p hp q hq)

private lemma eq_of_ring_hom_complex_lem_94 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : schemeDef_53 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    schemeRingHomComplexDef A hW p hp q hq ≫ auxDef_4687 A hW = p := by
  have e : (ringHomComplexDef_46 A hW p hp q hq).comp Algebra.TensorProduct.includeLeftRingHom =
      aux_sym_6692 A hW p hp := by
    ext a
    simp [ringHomComplexDef_46, ringHomAlgHomComplexDef]
  ext1
  change Spec.map (CommRingCat.ofHom (ringHomComplexDef_46 A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ aux_sym_7565 A hW) = p.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, scheme_eq_of_ring_hom_complex_lem]

private lemma eq_of_ring_hom_complex_lem_25 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : schemeDef_53 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : schemeDef_53 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    schemeRingHomComplexDef A hW p hp q hq ≫ auxDef_9250 A hW = q := by
  have e : (ringHomComplexDef_46 A hW p hp q hq).comp (Algebra.TensorProduct.includeRight :
      auxDef_208 A hW →ₐ[F] auxDef_208 A hW ⊗[F] auxDef_208 A hW).toRingHom = aux_sym_6692 A hW q hq := by
    ext c
    simp [ringHomComplexDef_46, ringHomAlgHomComplexDef]
  ext1
  change Spec.map (CommRingCat.ofHom (ringHomComplexDef_46 A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      auxDef_208 A hW →ₐ[F] auxDef_208 A hW ⊗[F] auxDef_208 A hW).toRingHom) ≫ aux_sym_7565 A hW) = q.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, scheme_eq_of_ring_hom_complex_lem]

private lemma eq_of_ring_hom_complex_lem_28 (A : AuxNs6036 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (P Q : A.aux_decl_252 emb)
    (hp : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (hq : ⊤ ≤ (Additive.toMul Q).left ⁻¹ᵁ W) :
    schemeRingHomComplexDef A hW _ hp _ hq ≫ auxDef_14098 A hW = Additive.toMul (Q - P) := by
  rw [auxDef_14098, ← Category.assoc, comp_lift, eq_of_ring_hom_complex_lem_25, ← Category.assoc,
    eq_of_ring_hom_complex_lem_94]
  rfl

private lemma deriv_of_ring_hom_complex_lem (A : AuxNs6036 F) {emb : F →+* ℂ}
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) (P : A.aux_decl_252 emb) (aux_sym_5632 : ℂ → A.aux_decl_252 emb)
    (hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W)
    (h_step_25907 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (aux_sym_5632 x)).left ⁻¹ᵁ W)
    (aux_sym_10493 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => aux_sym_3936 (Additive.toMul (aux_sym_5632 x)).left W c) 0 0)
    {U : A.toOver.left.Opens} (s : Γ(A.toOver.left, U))
    (hU : ⊤ ≤ (Additive.toMul (aux_sym_5632 0 - P)).left ⁻¹ᵁ U) :
    HasDerivAt (fun x => aux_sym_3936 (Additive.toMul (aux_sym_5632 x - P)).left U s) 0 0 := by
  classical
  let Φ : auxDef_208 A hW ⊗[F] auxDef_208 A hW → ℂ → ℂ := fun y x =>
    if hq : ⊤ ≤ (Additive.toMul (aux_sym_5632 x)).left ⁻¹ᵁ W then
      ringHomComplexDef_46 A hW (Additive.toMul P) hP (Additive.toMul (aux_sym_5632 x)) hq y else 0
  have hΦ : ∀ y, HasDerivAt (Φ y) 0 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      have e : Φ (a ⊗ₜ c) =ᶠ[𝓝 0] fun x => aux_sym_6692 A hW (Additive.toMul P) hP a *
          aux_sym_3936 (Additive.toMul (aux_sym_5632 x)).left W c := by
        filter_upwards [h_step_25907] with x hx
        simp only [Φ, hx, ↓reduceDIte, eq_of_ring_hom_complex_lem_64]
        congr 1
        exact (eq_of_scheme_lem_366 _ W hx c).symm
      simpa using
        ((aux_sym_10493 c).const_mul (aux_sym_6692 A hW (Additive.toMul P) hP a)).congr_of_eventuallyEq e
    | add y z hy hz =>
      have e : Φ (y + z) =ᶠ[𝓝 0] fun x => Φ y x + Φ z x := by
        filter_upwards [h_step_25907] with x hx
        simp only [Φ, hx, ↓reduceDIte, map_add]
      simpa using (hy.add hz).congr_of_eventuallyEq e
  have aux_sym_2439 : ⊤ ≤ (Additive.toMul (aux_sym_5632 0)).left ⁻¹ᵁ W := h_step_25907.self_of_nhds
  have aux_sym_6653 := eq_of_ring_hom_complex_lem_28 A hW P (aux_sym_5632 0) hP aux_sym_2439
  have h_step_18726 : (schemeRingHomComplexDef A hW _ hP _ aux_sym_2439).left.base (default : Spec (.of ℂ)) ∈
      (auxDef_14098 A hW).left ⁻¹ᵁ U := by
    have := hU (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
    rw [← aux_sym_6653] at this
    exact this
  obtain ⟨r, h_step_46878, hr0⟩ := (isAffineOpen_top (Spec (.of (auxDef_208 A hW ⊗[F] auxDef_208 A hW))))
    |>.exists_basicOpen_le (V := (auxDef_14098 A hW).left ⁻¹ᵁ U) ⟨_, h_step_18726⟩ trivial
  have aux_sym_1515 : ∀ x (hq : ⊤ ≤ (Additive.toMul (aux_sym_5632 x)).left ⁻¹ᵁ W)
      (y : Γ(Spec (.of (auxDef_208 A hW ⊗[F] auxDef_208 A hW)), ⊤)),
      aux_sym_3936 (schemeRingHomComplexDef A hW _ hP _ hq).left ⊤ y =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
    intro x hq y
    change aux_sym_3936 (Spec.map (CommRingCat.ofHom _)) ⊤ y = _
    rw [scheme_eq_of_complex_lem_2]
    simp only [Φ, hq, ↓reduceDIte]
    rfl
  have hmem : ∀ x (hq : ⊤ ≤ (Additive.toMul (aux_sym_5632 x)).left ⁻¹ᵁ W),
      (⊤ ≤ (schemeRingHomComplexDef A hW _ hP _ hq).left ⁻¹ᵁ (Spec _).basicOpen r ↔
        Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0) := by
    intro x hq
    refine (iff_of_scheme_complex_lem (V := ⊤) (schemeRingHomComplexDef A hW _ hP _ hq).left
      (fun _ _ => trivial) r).trans ?_
    rw [aux_sym_1515 x hq]
  have h0 : Φ ((Scheme.ΓSpecIso _).hom r) 0 ≠ 0 := (hmem 0 aux_sym_2439).mp fun y _ => by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) y default]
    exact hr0
  have aux_sym_8036 : ∀ᶠ x in 𝓝 (0 : ℂ), Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0 :=
    (hΦ _).continuousAt.eventually_ne h0
  obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers r)
    ((Spec _).presheaf.map (homOfLE h_step_46878).op ((auxDef_14098 A hW).left.app U s))
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.2
  have key := IsLocalization.mk'_spec (Γ(Spec (.of (auxDef_208 A hW ⊗[F] auxDef_208 A hW)),
    (Spec _).basicOpen r)) b m
  dsimp only at hb
  rw [hb, ← hn, map_pow] at key
  have e : (fun x => aux_sym_3936 (Additive.toMul (aux_sym_5632 x - P)).left U s) =ᶠ[𝓝 0]
      fun x => Φ ((Scheme.ΓSpecIso _).hom b) x / Φ ((Scheme.ΓSpecIso _).hom r) x ^ n := by
    filter_upwards [h_step_25907, aux_sym_8036] with x hq hx
    have hm := (hmem x hq).mpr hx
    have hd := eq_of_ring_hom_complex_lem_28 A hW P (aux_sym_5632 x) hP hq
    have halg : ∀ y, aux_sym_3936 (schemeRingHomComplexDef A hW _ hP _ hq).left ((Spec _).basicOpen r)
        (algebraMap Γ(Spec (.of (auxDef_208 A hW ⊗[F] auxDef_208 A hW)), ⊤)
          Γ(Spec (.of (auxDef_208 A hW ⊗[F] auxDef_208 A hW)),
            (Spec (.of (auxDef_208 A hW ⊗[F] auxDef_208 A hW))).basicOpen r) y) =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
      intro y
      rw [← aux_sym_1515 x hq y]
      exact eq_of_scheme_lem_292 _ (Scheme.basicOpen_le _ r) hm y
    have hs : aux_sym_3936 (schemeRingHomComplexDef A hW _ hP _ hq).left ((Spec _).basicOpen r)
        ((Spec _).presheaf.map (homOfLE h_step_46878).op ((auxDef_14098 A hW).left.app U s)) =
        aux_sym_3936 (Additive.toMul (aux_sym_5632 x - P)).left U s := by
      rw [eq_of_scheme_lem_292 _ h_step_46878 hm,
        eq_of_scheme_complex_lem _ _ _ (hm.trans (Scheme.Hom.preimage_mono _ h_step_46878)), ← hd]
      rfl
    have v := congrArg (ringHomDef_45 (schemeRingHomComplexDef A hW _ hP _ hq).left _ hm) key
    rw [map_mul, map_pow] at v
    simp only [← eq_of_scheme_lem_366 _ _ hm] at v
    rw [halg, halg, hs] at v
    rw [eq_div_iff (pow_ne_zero _ hx)]
    exact v
  have hq' : HasDerivAt (fun x => Φ ((Scheme.ΓSpecIso _).hom b) x /
      Φ ((Scheme.ΓSpecIso _).hom r) x ^ n) 0 0 := by
    convert (hΦ _).div ((hΦ _).pow n) (pow_ne_zero n h0) using 1
    simp
  exact hq'.congr_of_eventuallyEq e

theorem aux_lem_22598 : matrixDetRingHomDef_20 := by
  intro F _ A emb U t u N M hM aux_sym_4200 hN W _ hW z₀ hz₀ v aux_sym_6589
  by_contra hcon
  push Not at hcon
  let v' : Fin A.dim → ℂ := N.mulVec ((M : ℂ)⁻¹ • v)
  let P : A.aux_decl_252 emb := A.aux_sym_7692 u N M z₀
  let aux_sym_5632 : ℂ → A.aux_decl_252 emb := fun x => A.aux_sym_7692 u N M (z₀ + x • v)
  have h_step_233 : ∀ x, aux_sym_5632 x - P = u (x • v') := by
    intro x
    change u _ - u _ = u _
    rw [smul_add, Matrix.mulVec_add, map_add, add_sub_cancel_left, smul_comm,
      Matrix.mulVec_smul]
  have hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W := hz₀.self_of_nhds
  have h_step_25907 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (aux_sym_5632 x)).left ⁻¹ᵁ W := by
    have hl : Tendsto (fun x : ℂ => z₀ + x • v) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun x : ℂ => z₀ + x • v) := by fun_prop
      simpa using this.tendsto 0
    exact hl.eventually hz₀
  let L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hL : ∀ z, L z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_smul]
  have aux_sym_10493 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => aux_sym_3936 (Additive.toMul (aux_sym_5632 x)).left W c) 0 0 := by
    intro c
    obtain ⟨hopen, hdiff⟩ := aux_sym_4200.aux_sym_4241 W c
    have h_step_50922 : L z₀ ∈ {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ W} := by
      change ⊤ ≤ (Additive.toMul (u (L z₀))).left ⁻¹ᵁ W
      rw [hL]
      exact hP
    have h_step_29625 := (hdiff.differentiableAt (hopen.mem_nhds h_step_50922)).comp z₀ L.differentiableAt
    have h_step_55675 : (fun z => aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W c) =
        (fun z => aux_sym_3936 (Additive.toMul (u z)).left W c) ∘ L := by
      funext z
      simp only [Function.comp, hL]
      rfl
    have hg : HasFDerivAt (fun z => aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W c)
        (fderiv ℂ (fun z => aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W c) z₀)
        z₀ := by
      rw [h_step_55675]
      exact h_step_29625.hasFDerivAt
    have h_step_39849 : HasDerivAt (fun x : ℂ => z₀ + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have := hg.comp_hasDerivAt_of_eq (0 : ℂ) h_step_39849 (by simp)
    rw [hcon c] at this
    exact this
  have h_step_23455 : ⊤ ≤ (Additive.toMul (aux_sym_5632 0 - P)).left ⁻¹ᵁ U := by
    rw [h_step_233, zero_smul]
    exact aux_sym_4200.zero_mem
  have hi : ∀ i,
      HasDerivAt (fun x : ℂ => aux_sym_3936 (Additive.toMul (u (x • v'))).left U (t i)) 0 0 := by
    intro i
    have := deriv_of_ring_hom_complex_lem A hW P aux_sym_5632 hP h_step_25907 aux_sym_10493 (t i) h_step_23455
    simpa only [h_step_233] using this
  have hs : HasDerivAt (fun x : ℂ => x • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v'
  have hT := aux_sym_4200.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hs (by simp)
  have aux_sym_10642 : v' = 0 := by
    funext i
    simpa using (hasDerivAt_pi.mp hT i).unique (hi i)
  have h_step_8070 : (M : ℂ)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) aux_sym_6589
  exact hN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h_step_8070, aux_sym_10642⟩)

end aux_sym_5167.aux_sym_6953
