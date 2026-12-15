module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

theorem convex_measure_eq_lem_4526 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa only [Pi.smul_apply] using (hm m).const_smul t
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · funext μ
    simp [hz m hm']

theorem convex_measure_prop_lem_170 {n r : ℕ} {b c : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) (hc : ConvexMeasureNs1910 n c) (i : Fin (r + 1)) :
    ConvexMeasureNs1910 n (coreArithmeticDef_1914 r b c i) := by
  obtain ⟨artin_galois_exists_lem_376, ⟨B, hB⟩, supp_coeff_le_of_mvpoly_poly_lem_80, hbz⟩ := hb
  obtain ⟨abs_eq_lem_1044, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + C, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ
    exact (measurable_const.mul (artin_galois_exists_lem_376 m)).add (abs_eq_lem_1044 m)
  · simp only [coreArithmeticDef_1914]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hC m μ)
  · simp only [coreArithmeticDef_1914]
    exact add_le_add (mul_le_mul_of_nonneg_left (supp_coeff_le_of_mvpoly_poly_lem_80 m μ) (by positivity)) (hcd m μ)
  · funext μ
    simp [coreArithmeticDef_1914, hbz m hm, hcz m hm]

theorem convex_measure_le_lem_2640 {r : ℕ} {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * a) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have matrix_linear_exists_lem_1318 : 0 ≤ 2 * μ / (3 * a) := by positivity
  have core_arithmetic_eq_lem_1284 : 2 * μ / (3 * a) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  simp only [ArtinDedekindLSeries.ConvexMeasureNs188.rho]
  nlinarith [mul_nonneg matrix_linear_exists_lem_1318 (sub_nonneg.2 hir), mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_1284) matrix_linear_eq_zero_lem_1390]

theorem convex_measure_prop_lem_1524 {n r : ℕ} {a : ℝ} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b)
    (hc : ConvexMeasureNs1910 n c) (hbs : ∀ j μ, b j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * a) (i : Fin (r + 1)) :
    ConvexMeasureNs1910 n (zmodDef_240 r a b c i) := by
  obtain ⟨artin_galois_exists_lem_376, ⟨B, hB⟩, supp_coeff_le_of_mvpoly_poly_lem_80, hbz⟩ := hb
  obtain ⟨abs_eq_lem_1044, ⟨C, hC⟩, hcd, hcz⟩ := hc
  have matrix_linear_eq_lem_10524 : ∀ j μ, ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal * b j μ ≤
      (r : ℝ≥0) * B := by
    intro j μ
    by_cases h0 : b j μ = 0
    · simp [h0]
    obtain ⟨hμ0, hμ1⟩ := hbs j μ h0
    exact mul_le_mul' (convex_measure_le_lem_2640 ha hμ0 hμ1 i) (hB j μ)
  refine ⟨fun m => ?_, ⟨C + (r : ℝ≥0) * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal * b m μ
    exact (abs_eq_lem_1044 m).add ((Measurable.real_toNNReal (by fun_prop)).mul (artin_galois_exists_lem_376 m))
  · simp only [zmodDef_240]
    exact add_le_add (hC m μ) (matrix_linear_eq_lem_10524 m μ)
  · simp only [zmodDef_240]
    exact add_le_add (hcd m μ) (mul_le_mul_of_nonneg_left (supp_coeff_le_of_mvpoly_poly_lem_80 m μ) (by positivity))
  · funext μ
    simp [zmodDef_240, hbz m hm, hcz m hm]

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
