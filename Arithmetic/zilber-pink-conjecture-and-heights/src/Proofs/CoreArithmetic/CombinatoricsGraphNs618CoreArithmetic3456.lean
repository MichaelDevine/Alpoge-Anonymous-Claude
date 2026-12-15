module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618SumLeLog
import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArithArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232)

theorem core_arithmetic_prop_lem_3456 {mvpolyPolyDef_1426 core_arithmetic_lt_lem_170 polynomial_rings_eq_lem_1446 pB Φ yh : w.A.M.F} {R₁ core_arithmetic_mem_lem_582 complexAnalyticDef_78 B₁ δ E E' submoduleDef_112 UniformBounds : ℝ}
    (ν : MatrixLinearNs110.ConvexMeasureNs w.A) (hA : IsRat w.d mvpolyPolyDef_1426 R₁ core_arithmetic_mem_lem_582) (hB : IsRat w.d core_arithmetic_lt_lem_170 R₁ complexAnalyticDef_78) (hR : 1 ≤ R₁)
    (h_mem_hyp_3324 : w.d.logSumDef_14 ν mvpolyPolyDef_1426 ≤ submoduleDef_112) (h_step_hyp_6948 : w.d.logSumDef_14 ν core_arithmetic_lt_lem_170 ≤ UniformBounds) (h_sum_le_hyp_20 : dist mvpolyPolyDef_1426 polynomial_rings_eq_lem_1446 ≤ E) (h_step_hyp_38314 : dist core_arithmetic_lt_lem_170 pB ≤ E)
    (h_step_hyp_7622 : Φ.integrable_integral_eq_of_tendsto_lem = 0) (hΦ : w.ConvexMeasureNs14 Φ R₁ B₁ δ) (hd : dist ((polynomial_rings_eq_lem_1446 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh ≤ E')
    (hy0 : yh.integrable_integral_eq_of_tendsto_lem = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ submoduleDef_112 + UniformBounds + 2 * B₁ - 2 * zmodDef_96 ν Φ + zmodDef_96 ν yh + 10 ^ 6 * R₁ * Real.log (100 * R₁ / δ) +
      (2 * E + E' + 60 * δ) * logSumDef_12 ν := by
  have ht := artin_galois_le_lem_3294 ν
  obtain ⟨v₁, hv₁, h_eq_hyp_4590, h_step_hyp_44538⟩ := log_le_lem_1408 w hA h_step_hyp_7622 hΦ hδ hδ1 hR hR rfl rfl
  obtain ⟨v₂, hv₂, h_eq_hyp_3484, h_step_hyp_850⟩ := log_le_lem_1408 w hB h_step_hyp_7622 hΦ hδ hδ1 hR hR rfl rfl
  have h_step_hyp_43912 : w.ConvexMeasureNs14 v₂ (2 * (R₁ + R₁ + 4)) (w.d.D v₂) 0 :=
    ⟨v₂, ⟨hv₂.fin, hv₂.mean, hv₂.range, le_rfl⟩, (dist_self v₂).le⟩
  have hS₁ : (1 : ℝ) ≤ 2 * (R₁ + R₁ + 4) := by linarith
  obtain ⟨v₃, val_fld_5076, h_step_hyp_11816, h_step_hyp_40422⟩ := log_le_lem_1408 w hv₁ hv₂.mean h_step_hyp_43912 hδ hδ1 hS₁ hS₁ rfl rfl
  have h₁ := h_step_hyp_44538 ν
  have h₂ := h_step_hyp_850 ν
  have h₃ := h_step_hyp_40422 ν
  rw [artin_galois_eq_lem_7050 w.d ν v₃] at h₃
  rw [artin_galois_eq_lem_7050 w.d ν v₂] at h₂
  have h_le_hyp_740 : 0 ≤ w.d.D v₃ := w.d.convex_measure_eq_zero_lem_348 val_fld_5076.fin
  have hd₁ : dist v₁ (polynomial_rings_eq_lem_1446 ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 mvpolyPolyDef_1426 Φ polynomial_rings_eq_lem_1446 Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₁ (mvpolyPolyDef_1426 ⊞₂ Φ) (polynomial_rings_eq_lem_1446 ⊞₂ Φ)]
  have hd₂ : dist v₂ (pB ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 core_arithmetic_lt_lem_170 Φ pB Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₂ (core_arithmetic_lt_lem_170 ⊞₂ Φ) (pB ⊞₂ Φ)]
  have hd₃ : dist v₃ yh ≤ 2 * E + E' + 26 * δ := by
    have h12 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 v₁ v₂ (polynomial_rings_eq_lem_1446 ⊞₂ Φ) (pB ⊞₂ Φ)
    linarith [dist_triangle v₃ (v₁ ⊞₂ v₂) ((polynomial_rings_eq_lem_1446 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)),
      dist_triangle v₃ ((polynomial_rings_eq_lem_1446 ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh]
  have hb : zmodDef_96 ν v₃ ≤ zmodDef_96 ν yh + dist v₃ yh * logSumDef_12 ν := by
    have := abs_le_lem_2020 ν v₃ yh
    linarith [le_abs_self (zmodDef_96 ν v₃ - zmodDef_96 ν yh)]
  have hb' : dist v₃ yh * logSumDef_12 ν ≤ (2 * E + E' + 26 * δ) * logSumDef_12 ν :=
    mul_le_mul_of_nonneg_right hd₃ ht
  set MatrixLinearNs1324 := Real.log (100 * R₁ / δ) with h_step_hyp_54720
  have hR₀ : 0 ≤ R₁ := by linarith
  have h_tendsto_hyp_12 : ∀ S : ℝ, 1 ≤ S → S ≤ 28 * R₁ → 2 * S / δ ≤ 100 * R₁ / δ →
      2000 * S * Real.log (2 * S / δ) ≤ 2000 * (28 * R₁) * MatrixLinearNs1324 := by
    intro S hS1 hS h_le_hyp_11772
    have hpos : 0 < 2 * S / δ := by positivity
    have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]; linarith)
    have diff_on_diff_exists_lem_8 : Real.log (2 * S / δ) ≤ MatrixLinearNs1324 := Real.log_le_log hpos h_le_hyp_11772
    have := mul_le_mul hS diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by linarith)
    nlinarith
  have hK₁ := h_tendsto_hyp_12 (R₁ + R₁ + 4) (by linarith) (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_le_hyp_9340 : (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4 : ℝ) ≤ 28 * R₁ := by linarith
  have hK₃ := h_tendsto_hyp_12 (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4) (by linarith) h_le_hyp_9340
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_step_hyp_532 : 0 ≤ MatrixLinearNs1324 := Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have h_step_hyp_21180 : 0 ≤ R₁ * MatrixLinearNs1324 := mul_nonneg hR₀ h_step_hyp_532
  have h_le_hyp_8222 : 0 ≤ δ * logSumDef_12 ν := mul_nonneg hδ.le ht
  nlinarith [h₁, h₂, h₃, h_le_hyp_740, hb, hb', hK₁, hK₃, h_step_hyp_21180, h_le_hyp_8222]

end AnalyticZeroFree
