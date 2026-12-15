module
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CoreArithmetic.ConvexMeasureNs922LogLe1206

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs1046

open AnalyticZeroFree

theorem core_arithmetic_le_lem_5070 {c₀ : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h_step_hyp_6722 : ConvexMeasureNs326 c₀ sc g) : sc.T ^ 2 ≤ g.β := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hx0 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
  have hx : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    calc sc.e / sc.T ≤ (1 / sc.T) / sc.T := by gcongr; exact sc.tot_deg_le_lem_36
      _ = 1 / sc.T ^ 2 := by ring
  have hx1 : 1 / sc.T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sc.artin_galois_le_lem_1846]
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 2 :=
    calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
          pow_le_pow_of_le_one hx0 (hx.trans hx1) (by norm_num)
      _ = sc.e / sc.T := pow_one _
      _ ≤ 1 / sc.T ^ 2 := hx
  have hinv : g.β⁻¹ ≤ (sc.T ^ 2)⁻¹ :=
    (h_step_hyp_6722.1.2.trans (sc.prop_fld_2020.trans h4)).trans_eq (one_div _)
  exact (inv_le_inv₀ g.val_fld_5168 (by positivity)).1 hinv

theorem core_arithmetic_le_lem_2884 {c₀ c c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hcc : c' ≤ c) (h_step_hyp_6722 : ConvexMeasureNs326 c₀ sc g)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hW : ArtinGaloisNs1314 c sc g sc.T) (hG : (g.β * sc.T) ^ c ≤ sc.G) (hΛ : sc.G ^ c ≤ sc.ω.Λ) :
    ArtinGaloisNs1314 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ sc.G ^ c' ≤ sc.ω.Λ := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) (core_arithmetic_le_lem_5070 h_step_hyp_6722)
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : 1 ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  exact ⟨ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922.combinatorics_graph_prop_lem_716 hcc hW, (pow_le_pow_right₀ h_mem_hyp_3552 hcc).trans hG,
    (pow_le_pow_right₀ val_fld_2938 hcc).trans hΛ⟩

theorem core_arithmetic_le_of_exp_lem_32 {c₀ : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h_step_hyp_6722 : ConvexMeasureNs326 c₀ sc g) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {ϖ : ℝ≥0}
    {i₀ R : ℕ} (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R)
    (h_eq_hyp_8782 : (R : ℝ) ≤ sc.G ^ 3) : sc.T ≤ ϖ ∧ (ϖ : ℝ) ≤ sc.G := by
  have hβ := core_arithmetic_le_lem_5070 h_step_hyp_6722
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
  constructor
  · rw [hϖ]
    have h1 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.val_fld_5168.le matrix_linear_eq_lem_5150
    have h2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
    linarith
  · have h : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := (hR.trans h_eq_hyp_8782).trans_eq (by ring)
    exact le_of_mul_le_mul_right h (by positivity)

theorem exp_le_lem_226 {c₀ : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h_step_hyp_6722 : ConvexMeasureNs326 c₀ sc g) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Θ : ℝ}
    (h_mem_hyp_3552 : Real.log (g.β * sc.T) ≤ Θ) : sc.T ≤ Real.exp Θ := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) (core_arithmetic_le_lem_5070 h_step_hyp_6722)
  have hpos : 0 < g.β * sc.T := mul_pos g.val_fld_5168 (by linarith)
  have h := (Real.log_le_iff_le_exp hpos).1 h_mem_hyp_3552
  have h' : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs1046

end
