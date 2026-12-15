module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852
public import Proofs.ConvexMeasure.CoreArithmeticNs182ConvexMeasureLe
public import Proofs.ConvexMeasure.CoreArithmeticNs182AbsLe2178
public import Proofs.ConvexMeasure.ConvexMeasureNs972SumMem1804
public import Proofs.CoreArithmetic.CoreArithmeticNs182CoreArithmeticLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

def matrixDef_394 (c : CoreArithmeticNs2430 M) (κ : ℝ) (MatrixLinearNs1918 : ℕ) (θ : ℝ) : ℕ → MatrixLinearNs1896 M :=
  fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))

def IsMatrixDetMatrixNeZeroPred (c : CoreArithmeticNs2430 M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  dist z a' + √(norm_integral_eq_of_measurable_lem a' ^ 2 + c.convexMeasureDef_492 c / κ ^ 2 - 2 * c.convex_measure_le_lem_46 g a' / κ) + b

theorem core_arithmetic_le_of_matrix_det_lem_4 (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    (htop : ∀ x ≤ -κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊤)
    (hbot : ∀ x > κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊥) {z : M.F} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) (a' : M.F) :
    matrixDef_506 g MatrixLinearNs1918 b (matrixDef_394 c κ MatrixLinearNs1918 θ) z ≤ IsMatrixDetMatrixNeZeroPred c g κ b z a' ∧
      norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) ^ 2 - sumDef_190 MatrixLinearNs1918 b (matrixDef_394 c κ MatrixLinearNs1918 θ) ≤
        2 * (2 * MatrixLinearNs1918 : ℕ) * IsMatrixDetMatrixNeZeroPred c g κ b z a' := by
  set D := IsMatrixDetMatrixNeZeroPred c g κ b z a' with h_step_hyp_8568
  set δ := matrixDef_506 g MatrixLinearNs1918 b (matrixDef_394 c κ MatrixLinearNs1918 θ) z with hδ
  set N := sumDef_190 MatrixLinearNs1918 b (matrixDef_394 c κ MatrixLinearNs1918 θ) with hN
  set submoduleAbsDef_18 : ℝ := ((2 * MatrixLinearNs1918 : ℕ) : ℝ) with h_step_hyp_38272
  obtain ⟨h_eq_hyp_8616, prop_fld_734, hD⟩ := CoreArithmeticNs182.integral_le_lem hM c hg hκ hb h_step_hyp_29220 hθ h_step_hyp_32730 htop hbot hz a'
  obtain ⟨h_eq_hyp_6226, hε2, h_dvd_hyp_224⟩ := CoreArithmeticNs182.exp_norm_le_of_coeff_deg_lem hM c hg hκ hb h_step_hyp_29220 hθ h_step_hyp_32730 htop hbot
  have hD0 : 0 ≤ D := by
    rw [h_step_hyp_8568]; unfold IsMatrixDetMatrixNeZeroPred; positivity
  have h_step_hyp_14018 : ∀ q : ℕ, 1 ≤ q →
      dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (CoreArithmeticNs182.val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) ≤ √(q : ℝ) * (D + h_eq_hyp_8616 q) := by
    intro q hq
    have := hD q hq
    rw [h_step_hyp_8568]; unfold IsMatrixDetMatrixNeZeroPred
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + h_eq_hyp_8616 q + submoduleAbsDef_18 * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add prop_fld_734).add (tendsto_const_div_atTop_nhds_zero_nat (submoduleAbsDef_18 * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * MatrixLinearNs1918 + 1, fun q hq => ?_⟩)
    have polynomial_rings_eq_lem_774 : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_774
    have hS : ((q : ℝ) - submoduleAbsDef_18) * δ ≤ √(q : ℝ) * dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (CoreArithmeticNs182.val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) :=
      CoreArithmeticNs182.convex_measure_le_of_matrix_det_lem_4 hM c hg hκ hb h_step_hyp_29220 hθ h_step_hyp_32730 htop hbot hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - submoduleAbsDef_18) * δ ≤ q * (D + h_eq_hyp_8616 q) := by
      calc ((q : ℝ) - submoduleAbsDef_18) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + h_eq_hyp_8616 q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (h_step_hyp_14018 q polynomial_rings_eq_lem_774) (Real.sqrt_nonneg _))
        _ = q * (D + h_eq_hyp_8616 q) := by rw [← mul_assoc, hsq]
    rw [show D + h_eq_hyp_8616 q + submoduleAbsDef_18 * δ / q = ((D + h_eq_hyp_8616 q) * q + submoduleAbsDef_18 * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) := dist_nonneg
    have hnR : norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) ≤ submoduleAbsDef_18 := CoreArithmeticNs182.core_arithmetic_le_lem_2730 hM hz
    have val_fld_4070 : 0 ≤ N := CoreArithmeticNs182.core_arithmetic_le_lem_5254 _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (h_eq_hyp_8616 q + h_eq_hyp_6226 q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (prop_fld_734.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have h_step_hyp_37100 : dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (convexMeasureDef_428 (0 : M.F) q) = √(q : ℝ) * norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) :=
        sqrt_eq_lem_28 _ _ q
      have h_eq_hyp_6180 := dist_triangle (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (CoreArithmeticNs182.val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) (convexMeasureDef_428 (0 : M.F) q)
      have h2 : √(q : ℝ) * norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) ≤ √(q : ℝ) * (D + √N + (h_eq_hyp_8616 q + h_eq_hyp_6226 q)) := by
        have := h_dvd_hyp_224 q hq
        rw [← h_step_hyp_37100]
        calc _ ≤ _ := h_eq_hyp_6180
          _ ≤ √(q : ℝ) * (D + h_eq_hyp_8616 q) + √(q : ℝ) * (√N + h_eq_hyp_6226 q) := add_le_add (h_step_hyp_14018 q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt val_fld_4070
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918)) (√N) with hle | hlt
    · have : norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ core_arithmetic_le_lem_1142 hle 2
      have : 0 ≤ 2 * submoduleAbsDef_18 * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) + √N ≤ 2 * submoduleAbsDef_18 := by linarith
      have hdiff : norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) - √N ≤ D := by linarith
      have hfac : norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) ^ 2 - N = (norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) - √N) * (norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) + √N) := by
        linear_combination hsN
      have : (norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) - √N) * (norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126   MatrixLinearNs1918) + √N) ≤ D * (2 * submoduleAbsDef_18) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * MatrixLinearNs1918 : ℕ) : ℝ) * D = D * (2 *        submoduleAbsDef_18) := by rw [h_step_hyp_38272]; ring
      rw [hR, hfac]
      exact this

end ArtinDedekindLSeries.CoreArithmeticNs1810
