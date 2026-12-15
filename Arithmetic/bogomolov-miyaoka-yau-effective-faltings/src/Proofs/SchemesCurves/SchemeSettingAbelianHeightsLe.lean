import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct166

noncomputable section

namespace Arithmetic2.Parshin.SchemeSetting



namespace SchemesCurvesNs782

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial IntermediateField SmoothCurve

variable {F : Type} [Field F] (C : SmoothCurve F)

def IsAbelianHeightsLePred24 (x : C.X) : F →+* C.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial).hom

lemma schemes_curves_eq_lem_288 (x : C.X) (c : F) :
    algebraMap (C.X.presheaf.stalk x) C.field (IsAbelianHeightsLePred24 C x c) =
      algebraMap F C.field c := by
  have h : ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial) ≫
      C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial) =
      (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫
        C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
    simp only [Category.assoc]
    congr 2
    exact TopCat.Presheaf.germ_stalkSpecializes _ _ _
  exact congrArg (fun f => f.hom c) h

lemma schemes_curves_eq_lem_2026 (a : C.X.presheaf.stalk (genericPoint C.X)) :
    @algebraMap _ C.field _ _ (stalkFunctionFieldAlgebra C.X (genericPoint C.X)) a = a := by
  change (C.X.presheaf.stalkSpecializes _).hom a = a
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma scheme_eq_lem_108 (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    ((Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom).appTop =
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ ≫ (Scheme.ΓSpecIso _).inv := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  have : (Spec (C.X.presheaf.stalk x)).presheaf.map (homOfLE (le_top (a := ⊤))).op = 𝟙 _ := by
    rw [← (Spec (C.X.presheaf.stalk x)).presheaf.map_id]; rfl
  simp only [Category.assoc]
  rw [Scheme.ΓSpecIso_inv_naturality, this, Category.id_comp]

lemma schemes_curves_iff_lem (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    (Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ↔
      φ.hom.comp (IsAbelianHeightsLePred24 C x) = σ := by
  have core_arithmetic_eq_of_matrix_lem_356 : (Spec.map (CommRingCat.ofHom σ)).appTop =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom σ ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  constructor
  · intro h
    have h2 := congrArg (fun f => f.appTop) h
    simp only [scheme_eq_lem_108, core_arithmetic_eq_of_matrix_lem_356] at h2
    ext c
    have h3 := congrArg (fun f => ((Scheme.ΓSpecIso (.of F)).inv ≫ f ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom c) h2
    simpa [IsAbelianHeightsLePred24] using h3
  · intro h
    apply ext_of_isAffine
    rw [scheme_eq_lem_108, core_arithmetic_eq_of_matrix_lem_356]
    rw [← h]
    have e : CommRingCat.ofHom (φ.hom.comp (IsAbelianHeightsLePred24 C x)) =
        (Scheme.ΓSpecIso (.of F)).inv ≫
        C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ := by
      ext c; rfl
    rw [e]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1376 (g : SchemesCurvesStruct166) [NumberField F] (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) [IsLocalHom φ.hom]
    (hσ : φ.hom.comp (IsAbelianHeightsLePred24 C x) = σ) (t : C.field) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0)
    (a : C.X.presheaf.stalk x) (ha : algebraMap _ C.field a = t) (h_step_hyp_25766 : φ a = T) :
    x = genericPoint C.X := by
  have hunit : ∀ p : F[X], p ≠ 0 → IsUnit (p.eval₂ (IsAbelianHeightsLePred24 C x) a) := by
    intro p hp
    apply isUnit_of_map_unit φ.hom
    rw [Polynomial.hom_eval₂, hσ, h_step_hyp_25766]
    exact IsUnit.mk0 _ (fun h => hp (hT p h))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : F[X], algebraMap _ C.field (p.eval₂ (IsAbelianHeightsLePred24 C x) a) = aeval t p := by
    intro p
    rw [Polynomial.hom_eval₂, ha, aeval_def]
    congr 1
    ext c
    exact schemes_curves_eq_lem_288 C x c
  have matrix_linear_mem_lem_1702 : Transcendental F t := by
    rintro ⟨p, hp, matrix_linear_exists_lem_288⟩
    have h1 := (hunit p hp).map (algebraMap (C.X.presheaf.stalk x) C.field)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_exists_lem_288] at h1
    exact not_isUnit_zero h1
  obtain ⟨matrix_linear_le_lem_796, e, he⟩ := g.val_fld_2422 F C
  have hfin : FiniteDimensional F⟮t⟯ C.field := (g.IsMvpolyPolyExistsPred114 F C.field matrix_linear_le_lem_796).1 t matrix_linear_mem_lem_1702
  have hmem : ∀ y : C.field, (∃ b : C.X.presheaf.stalk x, algebraMap _ C.field b = y) →
      y ∈ (e x).1 := by
    intro y hy
    rw [← ValuationSubring.mem_toSubring, (he x).1]
    exact hy
  have hsub : ∀ y ∈ F⟮t⟯, y ∈ (e x).1 := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).1 hy
    by_cases hs : s = 0
    · simp [hs]
    · obtain ⟨u, hu⟩ := hunit s hs
      apply hmem
      refine ⟨r.eval₂ (IsAbelianHeightsLePred24 C x) a * ↑u⁻¹, ?_⟩
      rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, div_eq_mul_inv, map_units_inv, hu, matrix_linear_eq_of_mvpoly_poly_lem_12]
  have htop : (e x).1 = ⊤ := by
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
    let ψ : F⟮t⟯ →+* (e x).1 :=
      (algebraMap F⟮t⟯ C.field).codRestrict (e x).1 (fun z => hsub z z.2)
    have hW : IsIntegral (e x).1 y := by
      obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hint
      refine ⟨p.map ψ, matrix_linear_eq_lem_7668.map ψ, ?_⟩
      rw [eval₂_map]
      exact hp
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
    rw [← hw]
    exact w.2
  have h_mem_hyp_2526 : (e (genericPoint C.X)).1 = ⊤ := by
    by_contra h
    exact ((he _).2 h).2 rfl
  exact e.injective (Subtype.ext (htop.trans h_mem_hyp_2526.symm))

lemma schemes_curves_mem_lem_180 (K : Type) [Field K] (χ : K →+* ℂ) : IsLocalHom χ :=
  ⟨fun a h => isUnit_iff_ne_zero.2 (fun h0 => by simp [h0] at h)⟩

lemma schemes_curves_prop_lem_1062
    (χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ)
    [IsLocalHom χ.hom] (f : C.field) :
    HasValue (Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X)) f (χ f) := by
  obtain ⟨U, hU, u, hu⟩ := C.X.presheaf.exists_germ_eq f
  have matrix_linear_exists_lem_288 := congrArg Sigma.fst ((SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).apply_symm_apply
    ⟨genericPoint C.X, χ, inferInstance⟩)
  refine ⟨C.X.presheaf.germ U _ ?_ u, ?_, ?_⟩
  · convert hU using 1
    exact matrix_linear_exists_lem_288
  · change (C.X.presheaf.germ U _ _ ≫ C.X.presheaf.stalkSpecializes _).hom u = f
    rw [TopCat.Presheaf.germ_stalkSpecializes]
    exact hu
  · rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk,
      CommRingCat.comp_apply, hu]

lemma schemes_curves_eq_lem_3244 (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ)
    (hx : x = genericPoint C.X) :
    ∃ χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ,
      Spec.map φ ≫ C.X.fromSpecStalk x = Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X) ∧
      ∀ a, φ a = χ (algebraMap _ C.field a) := by
  subst hx
  exact ⟨φ, rfl, fun a => by rw [schemes_curves_eq_lem_2026]⟩

lemma norm_sum_eq_lem (g : SchemesCurvesStruct166) [NumberField F] (σ : F →+* ℂ) (m : ℕ)
    {n : ℕ} (s : Fin n → C.field) (t : C.field) (w : Fin n → ℂ) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0) :
    ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}, ‖∑ j, w j * q.1.2 j‖ₑ ^ (2 / m : ℝ) =
    ∑' χ : {χ : AbelianHeightsNs2 C.field σ // χ.1 t = T}, ‖∑ j, w j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ) := by
  have loc : ∀ χ : AbelianHeightsNs2 C.field σ,
      IsLocalHom (CommRingCat.ofHom (R := C.field) χ.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ).hom :=
    fun χ => schemes_curves_mem_lem_180 C.field χ.1
  let f : {χ : AbelianHeightsNs2 C.field σ // χ.1 t = T} → {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) //
      q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)} :=
    fun χ => ⟨(Spec.map (CommRingCat.ofHom (R := C.field) χ.1.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ) ≫
          C.X.fromSpecStalk (genericPoint C.X), fun j => χ.1.1 (s j)),
      (schemes_curves_iff_lem C σ _ _).2 χ.1.2,
      by
        have := loc χ.1
        obtain ⟨χ, hχ⟩ := χ
        subst hχ
        exact schemes_curves_prop_lem_1062 C _ t,
      fun j => by have := loc χ.1; exact schemes_curves_prop_lem_1062 C _ (s j)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨χ₁, h₁⟩, _⟩ ⟨⟨χ₂, h₂⟩, _⟩ h
      have h1 := congrArg (fun q => q.1.1) h
      have h2 : (⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₁ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₁, h₁⟩⟩ :
            Σ x, {f : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) =
          ⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₂ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₂, h₂⟩⟩ :=
        (SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).symm.injective h1
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at h2
      have h3 : χ₁ = χ₂ := congrArg CommRingCat.Hom.hom h2
      subst h3
      rfl
    · rintro ⟨⟨q₀, c⟩, val_fld_1804, hvt, hvs⟩
      obtain ⟨a, ha, h_step_hyp_25766⟩ := hvt
      have hq := Scheme.Spec_stalkClosedPointTo_fromSpecStalk q₀
      have h_eq_hyp_9072 := val_fld_1804
      rw [← hq] at h_eq_hyp_9072
      have hx := polynomial_rings_eq_of_mvpoly_poly_lem_1376 C g σ _ (Scheme.stalkClosedPointTo q₀)
        ((schemes_curves_iff_lem C σ _ _).1 h_eq_hyp_9072)
        t T hT a ha h_step_hyp_25766
      obtain ⟨χ, h_step_hyp_51500, hχ⟩ := schemes_curves_eq_lem_3244 C _ (Scheme.stalkClosedPointTo q₀) hx
      rw [h_step_hyp_51500] at h_eq_hyp_9072
      have h_eq_hyp_2418 := (schemes_curves_iff_lem C σ _ _).1 h_eq_hyp_9072
      refine ⟨⟨⟨χ.hom, h_eq_hyp_2418⟩, ?_⟩, ?_⟩
      · change χ t = T
        rw [← ha, ← hχ, h_step_hyp_25766]
      · apply Subtype.ext
        apply Prod.ext
        · exact h_step_hyp_51500.symm.trans hq
        · funext j
          obtain ⟨b, hb, hbc⟩ := hvs j
          change χ (s j) = c j
          rw [← hb, ← hχ, hbc]
  calc _ = ∑' χ : {χ : AbelianHeightsNs2 C.field σ // χ.1 t = T},
        (fun q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
          HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)} => ‖∑ j, w j * q.1.2 j‖ₑ ^ (2 / m : ℝ)) (f χ) :=
        (Equiv.tsum_eq (Equiv.ofBijective f hf) _).symm
    _ = _ := rfl

theorem ideal_exists_of_prime_lem (g : SchemesCurvesStruct166) : IntegralPoints := by
  intro F _ _ C a σ m n s t w _
  unfold witt_subspace_eq_lem_48 finPlaceNormSumDef
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1
  apply lintegral_congr_ae
  have hA : {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0}.Countable := by
    refine (Algebraic.countable ℚ ℂ).mono ?_
    rintro T ⟨p, hp, hpT⟩
    let _ : Algebra F ℂ := σ.toAlgebra
    have : IsScalarTower ℚ F ℂ :=
      IsScalarTower.of_algebraMap_eq fun q => by simp [RingHom.algebraMap_toAlgebra]
    have h1 : IsAlgebraic F T := ⟨p, hp, hpT⟩
    exact h1.restrictScalars (R := ℚ)
  have hae : ∀ᵐ T ∂(volume : Measure ℂ), T ∉ {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0} :=
    measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero volume)
  filter_upwards [hae] with T hT
  exact norm_sum_eq_lem C g σ m s t w T (fun p hp => by_contra fun h => hT ⟨p, h, hp⟩)

end SchemesCurvesNs782

theorem SchemesCurvesNs782 : IsSchemesCurvesEqPred94 := SchemesCurvesNs782.ideal_exists_of_prime_lem

end Arithmetic2.Parshin.SchemeSetting
