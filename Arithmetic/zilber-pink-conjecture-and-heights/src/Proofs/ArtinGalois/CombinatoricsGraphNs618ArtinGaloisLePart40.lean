module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear1008
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogAbsLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace AnalyticZeroFree.Field.ArtinGaloisNs980

theorem artin_galois_le_lem_2164 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := AnalyticZeroFree.log_abs_le_lem_40 h0
  have hb := AnalyticZeroFree.log_le_lem_690 (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem artin_galois_le_lem_1834 {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (h_step_hyp_16180 : x * T ≤ u ^ 2) : AnalyticZeroFree.coreArithmeticDef_620 x T ≤ 2 * u := by
  unfold AnalyticZeroFree.coreArithmeticDef_620
  have hb := artin_galois_le_lem_2164 h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end AnalyticZeroFree.Field.ArtinGaloisNs980

namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem MatrixLinearNs364.artin_galois_prop_lem_4 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328} {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364}
    {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.MatrixLinearNs364 w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h.exp_eventually_lem_18.1.2.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := by nlinarith
  have h_exists_hyp_204 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_hyp_3552 hcc
  exact { h with
    exp_eventually_lem_18 := ⟨AnalyticZeroFree.ConvexMeasureNs326.mono hcc h.exp_eventually_lem_18.1, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w h.exp_eventually_lem_18.2 val_fld_5822 hcc⟩
    card_le_fld_26 := le_trans deriv_coeff_nat_deg_le_lem_6 h.card_le_fld_26
    prop_fld_1504 := le_trans (mul_le_mul_of_nonneg_left h_exists_hyp_204 (pow_nonneg sc.artin_galois_le_lem_2418 _)) h.prop_fld_1504 }

end AnalyticZeroFree.Field.CoreArithmeticNs3528
