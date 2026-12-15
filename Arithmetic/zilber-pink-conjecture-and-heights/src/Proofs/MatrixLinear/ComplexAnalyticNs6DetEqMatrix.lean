import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

private lemma det_eq_of_matrix_lem_90 {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have h_step_hyp_5936 : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have h_step_hyp_52078 : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [h_step_hyp_5936, h_step_hyp_52078, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma matrix_linear_eq_of_matrix_lem_938 {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma matrix_sum_eq_lem_14 {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma matrix_linear_eq_lem_5616 {g : CoreArithmeticNs1034} (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 ℂ γ * complexAnalyticDef_30 ℂ γ⁻¹ = 1 := by
  have h1 : g.ρ γ * g.ρ γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [complexAnalyticDef_30]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem submodule_eq_lem_210 : IsComplexAnalyticEqPred260 := by
  unfold IsComplexAnalyticEqPred260 PolynomialRingsNs120 IsAbelianHeightsExistsPred94
  intro val_fld_4958 val_fld_5548 g m d _ _ U v1 C h S Γ 𝔥 s artinGaloisDef_1108 polynomial_rings_lt_lem_158 hcov hpre hΓ h_step_hyp_61992 hs hgm h0 matrix_linear_eq_of_mvpoly_poly_lem_12 γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : AbelianHeightsNs14 g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (complexAnalyticDef_136 ℂ γ b - b) = 0
  let WittSubspaceNs304 : WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) → AbelianHeightsNs14 g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let CombinatoricsGraphNs978 : WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) → AbelianHeightsNs14 g ℂ := fun p =>
    WittSubspaceNs304 p * (C.IsPrimeAbsMemPred p.2.1).adjugate * b * C.IsPrimeAbsMemPred p.2.1 * (WittSubspaceNs304 p).adjugate -
      ((WittSubspaceNs304 p).det * (C.IsPrimeAbsMemPred p.2.1).det) • b
  let F : WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) → ℂ := fun p => ℓ (CombinatoricsGraphNs978 p)
  have h_mem_hyp_488 : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, diff_det_eq_of_matrix_lem_6⟩ := val_fld_4958 ℂ (WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)) {p}
    have hE : IsAnalyticMatrixMatrixEqPred ℂ WittSubspaceNs304 {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : IsAnalyticMatrixMatrixEqPred ℂ (fun q : WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) => C.IsPrimeAbsMemPred q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (complexAnalyticDef_90 g) (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (TensorLiouvilleUltraNs g (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) => r.2.1)
        (C.val_fld_4678 i j q.2.1 (h_step_hyp_61992 q hp)) hpr
    have hbc : IsAnalyticMatrixMatrixEqPred ℂ (fun _ : WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨h_det_ne_zero_hyp_54, h_step_hyp_62434, -⟩ := diff_det_eq_of_matrix_lem_6 _ WittSubspaceNs304 hE
    obtain ⟨h_det_eq_hyp_22, h_step_hyp_48778, -⟩ := diff_det_eq_of_matrix_lem_6 _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE h_step_hyp_48778).1 hbc).1
      hG).1 h_step_hyp_62434).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => CombinatoricsGraphNs978 q i j) p := fun i j => by
      simp only [CombinatoricsGraphNs978, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((h_det_ne_zero_hyp_54 p rfl).mul (h_det_eq_hyp_22 p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, CombinatoricsGraphNs978 q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => matrix_sum_eq_lem_14 ℓ (CombinatoricsGraphNs978 q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → TensorLiouvilleUltraNs g (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) := fun w => (s w, fun e => artinGaloisDef_1108 w e.1 e.2)
  have hσ : ContinuousAt σ polynomial_rings_lt_lem_158 :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 polynomial_rings_lt_lem_158 rfl).continuousAt)
  have h_step_hyp_45718 : ∀ w, WittSubspaceNs304 (w, σ w) = artinGaloisDef_1108 w := fun w => by ext i j; rfl
  have h_step_hyp_7254 : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with w ⟨h_step_hyp_60128, h_le_hyp_4532, hc⟩
    refine ⟨h_step_hyp_60128, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) h_le_hyp_4532
    have h_eq_hyp_6200 := hc.1
    have hX : (artinGaloisDef_1108 w).det ≠ 0 := by
      rw [Matrix.det_mul] at h_eq_hyp_6200
      exact left_ne_zero_of_mul h_eq_hyp_6200
    have h_mem_hyp_1758 : IsUnit (C.IsPrimeAbsMemPred (s w)).det := isUnit_iff_ne_zero.mpr hY
    have h_det_hyp_82 : IsUnit (artinGaloisDef_1108 w).det := isUnit_iff_ne_zero.mpr hX
    have h_matrix_eq_hyp : (C.G (s w))⁻¹ = C.μ (s w) • (C.IsPrimeAbsMemPred (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [ComplexAnalyticNs122.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ h_mem_hyp_1758])
    have hconj : artinGaloisDef_1108 w * (C.G (s w))⁻¹ * b * (artinGaloisDef_1108 w * (C.G (s w))⁻¹)⁻¹ =
        artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹ * b * (C.IsPrimeAbsMemPred (s w) * (artinGaloisDef_1108 w)⁻¹) := by
      rw [h_matrix_eq_hyp, Matrix.mul_smul]
      refine matrix_linear_eq_of_matrix_lem_938 _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ h_mem_hyp_1758, Matrix.mul_nonsing_inv _ h_det_hyp_82]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, CombinatoricsGraphNs978, h_step_hyp_45718]
    rw [det_eq_of_matrix_lem_90 _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have witt_subspace_eq_zero_lem_174 := val_fld_5548 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) h S Γ hcov hpre F h_mem_hyp_488 ⟨polynomial_rings_lt_lem_158, σ, hσ, h_step_hyp_7254⟩
  obtain ⟨hp0, h_prod_ne_zero_hyp_6, hc0⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds
  have h_eq_hyp_1808 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.schemes_curves_eq_lem_248 γ⁻¹ h_eq_hyp_1808 (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158) hp0
  have h_mem_hyp_926 := witt_subspace_eq_zero_lem_174 _ hq
  obtain ⟨κ, hκ, h_le_hyp_1668⟩ := C.zmod_eq_lem_226 γ⁻¹ (hΓ h_eq_hyp_1808) (s polynomial_rings_lt_lem_158) (h_step_hyp_61992 _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s polynomial_rings_lt_lem_158) h_prod_ne_zero_hyp_6
  set A := C.IsPrimeAbsMemPred (s polynomial_rings_lt_lem_158) with h_step_hyp_60346
  have h_not_hyp_8 : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : complexAnalyticDef_30 ℂ γ⁻¹ * complexAnalyticDef_30 ℂ γ = 1 := by
    simpa using matrix_linear_eq_lem_5616 γ⁻¹
  have hX : (artinGaloisDef_1108 polynomial_rings_lt_lem_158).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have h_det_ne_zero_hyp_16 : (complexAnalyticDef_30 ℂ γ⁻¹).det ≠ 0 := by
    intro h_deriv_hyp_28
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, h_deriv_hyp_28, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (complexAnalyticDef_30 ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero h_det_ne_zero_hyp_16 hA)
  have hXe : artinGaloisDef_1108 polynomial_rings_lt_lem_158 = (C.μ (s polynomial_rings_lt_lem_158))⁻¹ • A := h0
  have h_matrix_eq_hyp_4 : (artinGaloisDef_1108 polynomial_rings_lt_lem_158)⁻¹ = C.μ (s polynomial_rings_lt_lem_158) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ h_not_hyp_8])
  have h_matrix_eq_hyp_20 : (κ • (complexAnalyticDef_30 ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * complexAnalyticDef_30 ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h_not_hyp_8, hPi])
  have hXY : artinGaloisDef_1108 polynomial_rings_lt_lem_158 * (κ • (complexAnalyticDef_30 ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s polynomial_rings_lt_lem_158))⁻¹ * κ⁻¹) • complexAnalyticDef_30 ℂ γ := by
    rw [h_matrix_eq_hyp_20, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ h_not_hyp_8]
  have hYX : κ • (complexAnalyticDef_30 ℂ γ⁻¹ * A) * (artinGaloisDef_1108 polynomial_rings_lt_lem_158)⁻¹ = (κ * C.μ (s polynomial_rings_lt_lem_158)) • complexAnalyticDef_30 ℂ γ⁻¹ := by
    rw [h_matrix_eq_hyp_4, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ h_not_hyp_8]
  simp only [F, CombinatoricsGraphNs978, IsAbsEqPred26] at h_mem_hyp_926
  rw [show WittSubspaceNs304 (polynomial_rings_lt_lem_158, complexAnalyticDef_36 γ⁻¹ (σ polynomial_rings_lt_lem_158).1, (σ polynomial_rings_lt_lem_158).2) = artinGaloisDef_1108 polynomial_rings_lt_lem_158 from by ext i j; rfl,
    show (σ polynomial_rings_lt_lem_158).1 = s polynomial_rings_lt_lem_158 from rfl, h_le_hyp_1668, det_eq_of_matrix_lem_90 _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at h_mem_hyp_926
  have hconj : ((C.μ (s polynomial_rings_lt_lem_158))⁻¹ * κ⁻¹) • complexAnalyticDef_30 ℂ γ * b * ((κ * C.μ (s polynomial_rings_lt_lem_158)) • complexAnalyticDef_30 ℂ γ⁻¹) =
      complexAnalyticDef_136 ℂ γ b := by
    simp only [complexAnalyticDef_136, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s polynomial_rings_lt_lem_158) * ((C.μ (s polynomial_rings_lt_lem_158))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at h_mem_hyp_926
  exact (mul_eq_zero.mp h_mem_hyp_926).resolve_left (mul_ne_zero hX hY)

end PureShimura.ComplexAnalyticNs6
