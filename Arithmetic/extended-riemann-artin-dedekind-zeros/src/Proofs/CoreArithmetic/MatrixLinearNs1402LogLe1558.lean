module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402

theorem log_le_lem_1558 {artinGaloisDef_1328 R B B₁ κ : ℝ} (hc : 100 ≤ artinGaloisDef_1328) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (h_le_hyp_2576 : κ ≤ 1) :
    artinGaloisDef_1328 + artinGaloisDef_1328 * (2 * artinGaloisDef_1328 * R + 4) * Real.log (2 * (2 * artinGaloisDef_1328 * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (artinGaloisDef_1328 * (4 * artinGaloisDef_1328 * R + 10) * Real.log (2 * (4 * artinGaloisDef_1328 * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (artinGaloisDef_1328 * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * artinGaloisDef_1328 ^ 3 * R * Real.log (100 * artinGaloisDef_1328 * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < artinGaloisDef_1328 := by linarith
  have h_step_hyp_14068 : 0 < R := by linarith
  have hcR : 100 ≤ artinGaloisDef_1328 * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    intro a
    rw [div_div_eq_mul_div]
    ring
  rw [hrw (2 * artinGaloisDef_1328 * R + 4), hrw (4 * artinGaloisDef_1328 * R + 10), hrw R]
  set D := B + B₁ + 3 with hD
  have val_fld_3162 : 3 ≤ D := by linarith
  set X := 100 * artinGaloisDef_1328 * R * D / κ with hX
  have hbound : ∀ a : ℝ, 1 ≤ a → 20 * a ≤ 100 * artinGaloisDef_1328 * R →
      0 ≤ Real.log (20 * a * D / κ) ∧ Real.log (20 * a * D / κ) ≤ Real.log X := by
    intro a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406
    have h1 : 1 ≤ 20 * a * D / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    have h2 : 20 * a * D / κ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have h_le_hyp_8760 : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have val_fld_5668 : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ X := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hle
  obtain ⟨h_nat_deg_le_hyp_60, l1⟩ := hbound (2 * artinGaloisDef_1328 * R + 4) (by nlinarith) (by nlinarith)
  obtain ⟨h_le_hyp_3634, sqrtNormIntegralDef⟩ := hbound (4 * artinGaloisDef_1328 * R + 10) (by nlinarith) (by nlinarith)
  obtain ⟨h_step_hyp_1398, core_arithmetic_le_lem_1308⟩ := hbound R hR (by nlinarith)
  set L := Real.log X
  set a1 := Real.log (20 * (2 * artinGaloisDef_1328 * R + 4) * D / κ)
  set a2 := Real.log (20 * (4 * artinGaloisDef_1328 * R + 10) * D / κ)
  set a3 := Real.log (20 * R * D / κ)
  have h_finrank_le_hyp_46 : L ≤ L ^ 2 := by nlinarith
  have s1 : a1 ^ 2 ≤ L ^ 2 := by nlinarith
  have t0 : artinGaloisDef_1328 ≤ artinGaloisDef_1328 * L ^ 2 := by nlinarith
  have t1 : artinGaloisDef_1328 * (2 * artinGaloisDef_1328 * R + 4) * a1 ^ 2 ≤ artinGaloisDef_1328 * (2 * artinGaloisDef_1328 * R + 4) * L ^ 2 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 : artinGaloisDef_1328 * (4 * artinGaloisDef_1328 * R + 10) * a2 ≤ artinGaloisDef_1328 * (4 * artinGaloisDef_1328 * R + 10) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have matrix_linear_le_lem_2088 : artinGaloisDef_1328 * R * a3 ≤ artinGaloisDef_1328 * R * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcc : 100 * (artinGaloisDef_1328 * R) ≤ artinGaloisDef_1328 * (artinGaloisDef_1328 * R) := mul_le_mul_of_nonneg_right hc (by linarith)
  have matrix_linear_lt_lem_352 : artinGaloisDef_1328 * L ^ 2 * (10 * artinGaloisDef_1328 * R + 2 * R + 25) ≤ artinGaloisDef_1328 * L ^ 2 * (100 * artinGaloisDef_1328 ^ 2 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352]

theorem core_arithmetic_le_lem_402 {artinGaloisDef_1328 E κ δ : ℝ} (hc : 100 ≤ artinGaloisDef_1328) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (h_step_hyp_25952 : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((artinGaloisDef_1328 + 1) * E + 3 * δ) + (artinGaloisDef_1328 * E + 3 * δ) + 2 * ((artinGaloisDef_1328 + 1) * κ + 3 * δ) ≤
      10 * artinGaloisDef_1328 * (E + κ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hE, mul_le_mul_of_nonneg_right hc hκ.le]

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
