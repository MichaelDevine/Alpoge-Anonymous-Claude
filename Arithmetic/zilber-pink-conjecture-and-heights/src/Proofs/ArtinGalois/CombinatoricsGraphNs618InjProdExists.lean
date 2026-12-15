module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLeLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem IsInjProdExistsPred {mvpolyPolyDef_1426 core_arithmetic_lt_lem_170 polynomial_rings_eq_lem_1446 pB Φ₁ Φ₂ : w.W.M.F} {R B B₁ δ E submoduleDef_112 UniformBounds : ℝ} (ν : w.ConvexMeasureNs)
    (hA : w.IsRat mvpolyPolyDef_1426 R B) (hB : w.IsRat core_arithmetic_lt_lem_170 R B) (h_mem_hyp_3324 : w.logSumDef_14 ν mvpolyPolyDef_1426 ≤ submoduleDef_112) (h_step_hyp_6948 : w.logSumDef_14 ν core_arithmetic_lt_lem_170 ≤ UniformBounds)
    (h_sum_le_hyp_20 : dist mvpolyPolyDef_1426 polynomial_rings_eq_lem_1446 ≤ E) (h_step_hyp_38314 : dist core_arithmetic_lt_lem_170 pB ≤ E) (h_step_hyp_27830 : Φ₁.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_33222 : Φ₂.integrable_integral_eq_of_tendsto_lem = 0)
    (hΦ₁ : w.ConvexMeasureNs14 Φ₁ R B₁ δ) (hΦ₂ : w.ConvexMeasureNs14 Φ₂ R B₁ δ) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.artinGaloisDef_1328 * R * Real.log (100 * R / δ)) ∧
      dist y ((polynomial_rings_eq_lem_1446 ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂) ≤ 2 * E + 30 * δ ∧
      w.logSumDef_14 ν y ≤ submoduleDef_112 + UniformBounds + 2 * B₁ - zmodDef_96 ν Φ₁ - zmodDef_96 ν Φ₂ + 100 * w.artinGaloisDef_1328 * R * Real.log (100 * R / δ) +
        30 * δ * w.logSumDef_12 ν := by
  obtain ⟨v₁, hv₁, h_eq_hyp_4590, h_step_hyp_44538⟩ :=
    log_le_lem_1408 w (S := R + R + 4) (E := δ + 8 * δ) hB h_step_hyp_27830 hΦ₁ hδ hδ1 hR hR rfl rfl
  have h_step_hyp_33596 : w.ConvexMeasureNs14 v₁ (2 * (R + R + 4)) (w.height_2 v₁) 0 :=
    ⟨v₁, ⟨hv₁.fin, hv₁.mean, hv₁.range, le_rfl⟩, by simp⟩
  obtain ⟨v₂, hv₂, h_eq_hyp_3484, h_step_hyp_850⟩ :=
    log_le_lem_1408 w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv₁.mean h_step_hyp_33596 hδ hδ1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, h_step_hyp_13630⟩ :=
    log_le_lem_1408 w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv₂ h_step_hyp_33222 hΦ₂ hδ hδ1
      (by linarith) hR rfl rfl
  have hc : 0 < w.artinGaloisDef_1328 := lt_of_lt_of_le (by exact_mod_cast w.card_lt_lem) w.finrank_card_le_lem_22
  set Λ := Real.log (100 * R / δ) with hΛ
  have h_le_hyp_6862 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have diff_on_diff_exists_lem_8 : ∀ T : ℝ, 0 < T → T ≤ 100 * R → Real.log (T / δ) ≤ Λ := fun T hT hT' =>
    Real.log_le_log (div_pos hT hδ) (by gcongr)
  have h₁ : w.artinGaloisDef_1328 * (R + R + 4) * Real.log (2 * (R + R + 4) / δ) ≤ w.artinGaloisDef_1328 * (R + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (diff_on_diff_exists_lem_8 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₂ : w.artinGaloisDef_1328 * (R + 2 * (R + R + 4) + 4) * Real.log (2 * (R + 2 * (R + R + 4) + 4) / δ) ≤
      w.artinGaloisDef_1328 * (R + 2 * (R + R + 4) + 4) * Λ :=
    mul_le_mul_of_nonneg_left (diff_on_diff_exists_lem_8 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₃ : w.artinGaloisDef_1328 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) *
        Real.log (2 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) / δ) ≤
      w.artinGaloisDef_1328 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (diff_on_diff_exists_lem_8 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have hK : 0 ≤ w.artinGaloisDef_1328 * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le h_le_hyp_6862) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv₂.ht, hv₁.ht]
  · have e₁ := CoreArithmeticNs3666.convex_measure_eq_lem_7224 v₂ Φ₂ (polynomial_rings_eq_lem_1446 ⊞₂ (pB ⊞₂ Φ₁)) Φ₂
    have e₂ := dist_triangle v₂ (mvpolyPolyDef_1426 ⊞₂ v₁) (polynomial_rings_eq_lem_1446 ⊞₂ (pB ⊞₂ Φ₁))
    have e₃ := CoreArithmeticNs3666.convex_measure_eq_lem_7224 mvpolyPolyDef_1426 v₁ polynomial_rings_eq_lem_1446 (pB ⊞₂ Φ₁)
    have e₄ := dist_triangle v₁ (core_arithmetic_lt_lem_170 ⊞₂ Φ₁) (pB ⊞₂ Φ₁)
    have e₅ := CoreArithmeticNs3666.convex_measure_eq_lem_7224 core_arithmetic_lt_lem_170 Φ₁ pB Φ₁
    have e₆ := dist_triangle y (v₂ ⊞₂ Φ₂) ((polynomial_rings_eq_lem_1446 ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂)
    simp only [dist_self, add_zero] at e₁ e₅
    linarith
  · have hT : 0 ≤ δ * w.logSumDef_12 ν := mul_nonneg hδ.le (AnalyticZeroFree.Field.Quantitative.artin_galois_le_lem_3294 ν)
    have hd₁ : w.logSumDef_14 ν v₁ = w.height_2 v₁ - zmodDef_96 ν v₁ := rfl
    have k₁ := h_step_hyp_44538 ν
    have k₂ := h_step_hyp_850 ν
    have k₃ := h_step_hyp_13630 ν
    linarith

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
