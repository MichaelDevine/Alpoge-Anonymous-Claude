module
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1182

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem core_arithmetic_le_lem_4212 {T e : ℝ} {c c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ c)⁻¹)
    (hc : c₁ + 2 ≤ c) : 100 * e * T ≤ (T ^ c₁)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hc' : T ^ c₁ * T ^ 2 ≤ T ^ c := by
    rw [← pow_add]
    exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have hpc : 0 < T ^ c := by positivity
  have hpc₁ : 0 < T ^ c₁ := by positivity
  have h1 : 100 * e * T ≤ T ^ 2 * (T ^ c)⁻¹ := by
    have h_le_hyp_11280 : 100 * T ≤ T ^ 2 := by nlinarith
    have hinv : 0 ≤ (T ^ c)⁻¹ := by positivity
    calc 100 * e * T = (100 * T) * e := by ring
      _ ≤ T ^ 2 * (T ^ c)⁻¹ := mul_le_mul h_le_hyp_11280 he he0 (by positivity)
  have h2 : T ^ 2 * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpc, ← div_eq_inv_mul, le_div_iff₀ hpc₁]
    linarith
  linarith

theorem zmod_le_lem_118 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) (X : towerBound → ZMod q), MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 ≤ sumIntegralDef sc.n a a + (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 2, fun c hc w sc g hR q _ a J X hX => ?_⟩
  have h := J.abs_le_of_zmod_lem w hX
  have h_eq_hyp_322 := core_arithmetic_le_lem_4212 sc.artin_galois_le_lem_1846 sc.polynomial_rings_lt_lem_40.le hR.1.1 hc
  have h' := (abs_le.mp h).2
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1182
