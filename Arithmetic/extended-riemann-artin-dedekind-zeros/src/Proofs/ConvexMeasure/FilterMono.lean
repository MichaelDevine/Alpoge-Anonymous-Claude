module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem ConvexMeasureNs1330.mono {c c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : ConvexMeasureNs1330 c sc g) (hc : c' ≤ c) : ConvexMeasureNs1330 c' sc g := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  have hβ : 1 ≤ g.β := le_trans h1 h.exp_eventually_lem_18.2.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hG : (1 : ℝ) ≤ sc.G := le_trans hT sc.polynomial_rings_le_lem_1844
  exact ⟨ConvexMeasureNs326.mono hc h.exp_eventually_lem_18, le_trans (pow_le_pow_right₀ h_mem_hyp_3552 hc) h.matrix_linear_mem_of_mvpoly_poly_lem_134,
    le_trans (pow_le_pow_right₀ hG hc) h.prop_fld_1558, h.polynomial_rings_exists_lem_300⟩

theorem convex_measure_le_lem_526 {C C' c c' r : ℕ} {ε : ℝ} (sc : CoreArithmeticNs3364) (hε : 0 < ε) (hC : C' ≤ C) (hc : c' ≤ c) :
    ((C' : ℝ) / ε) ^ r * sc.T ^ c' ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_31332 : (C' : ℝ) / ε ≤ C / ε := div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le
  have h0 : (0 : ℝ) ≤ C' / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  exact mul_le_mul (pow_le_pow_left₀ h0 h_step_hyp_31332 r) (pow_le_pow_right₀ hT hc) (by positivity)
    (pow_nonneg (h0.trans h_step_hyp_31332) r)

theorem convex_measure_le_lem_3250 (ϖ : ℝ≥0) {Θ : ℝ} (hΘ : 1 ≤ Θ) {a b : ℕ} (hab : a ≤ b) :
    (ϖ : ℝ) * Θ ^ a ≤ ϖ * Θ ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ hab) ϖ.coe_nonneg

theorem convex_measure_le_lem_4126 (sc : CoreArithmeticNs3364) {IsMatrixLinearNePred4 : ℝ} (hR : 0 ≤ IsMatrixLinearNePred4) {a b : ℕ} (hab : a ≤ b) :
    IsMatrixLinearNePred4 * sc.T ^ a ≤ IsMatrixLinearNePred4 * sc.T ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.artin_galois_le_lem_1846]) hab) hR

theorem ConvexMeasureNs2232.mono {C c C' c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl val_fld_1420 : ℕ} (h : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) (hC : C' ≤ C) (hc : c' ≤ c) :
    ConvexMeasureNs2232 C' c' sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 := by
  have hΘ : (1 : ℝ) ≤ Θ := by linarith [h.core_arithmetic_le_lem_686]
  refine { h with core_arithmetic_le_lem_4586 := ?_, prop_fld_538 := ?_, convex_measure_le_lem_1188 := ?_ }
  · exact le_trans (by exact_mod_cast hC) h.core_arithmetic_le_lem_4586
  · exact le_trans (pow_le_pow_right₀ hΘ hc) h.prop_fld_538
  · exact le_trans (convex_measure_le_lem_526 sc h.ε_pos hC hc) h.convex_measure_le_lem_1188

theorem convex_measure_le_lem_1566 (sc : CoreArithmeticNs3364) (k : ℕ) : 0 ≤ ConvexMeasureNs1482.tendstoDef sc k :=
  Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _

theorem log_abs_le_lem_178 (sc : CoreArithmeticNs3364) (k : ℕ) : ConvexMeasureNs1482.tendstoDef sc k ≤ 1 := by
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.artin_galois_le_lem_1846]) (by linarith)

theorem matrix_linear_le_lem_866 (sc : CoreArithmeticNs3364) (k : ℕ) : ConvexMeasureNs1482.tendstoDef sc k ≤ ConvexMeasureNs1482.tendstoDef sc (k + 1) := by
  unfold ConvexMeasureNs1482.tendstoDef
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.artin_galois_le_lem_1846])
  have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  rw [pow_succ]
  nlinarith

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} in
theorem Le.core_arithmetic_le_lem_78 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ}
    {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_log_hyp_334 => (h.2 A X h_log_hyp_334).trans hδ⟩

theorem ConvexMeasureNs1330.convex_measure_le_lem_1900 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h : ConvexMeasureNs1330 c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  exact one_le_mul_of_one_le_of_one_le (le_trans h1 h.exp_eventually_lem_18.2.2.2.1) hT

theorem ConvexMeasureNs1216.mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : ConvexMeasureNs1216 K Q) (hK : K' ≤ K) :
    ConvexMeasureNs1216 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem convex_measure_le_lem_1656 (sc : CoreArithmeticNs3364) {IsMatrixLinearNePred4 q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : IsMatrixLinearNePred4 * sc.T ^ b ≤ q) : IsMatrixLinearNePred4 * sc.T ^ a ≤ q := by
  rcases le_total 0 IsMatrixLinearNePred4 with hR | hR
  · exact le_trans (convex_measure_le_lem_4126 sc hR hab) h
  · have := pow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.artin_galois_le_lem_1846]) a
    nlinarith

end ArtinDedekindLSeries.Filter
