module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
import Proofs.ConvexMeasure.FilterConvexMeasureEqPart2
import Proofs.ConvexMeasure.FilterMono
import Proofs.ConvexMeasure.ConvexMeasureNs1492ConvexMeasure424
import Proofs.ConvexMeasure.CombinatoricsGraphNs390ConvexMeasureLog
import Proofs.ConvexMeasure.ConvexMeasureNs932ConvexMeasure778
import Proofs.ConvexMeasure.ConvexMeasureNs1966ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs234

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_of_log_inj_lem_2 : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (ConvexMeasureNs1988.coreArithmeticDef_2316 (5 * m : ℝ≥0))
        (ConvexMeasureNs1482.tendstoDef sc 6) := by
  obtain ⟨C₁, c₁, h_eq_hyp_4572⟩ := convex_measure_exists_lem_410
  obtain ⟨c₂, hfl⟩ := ConvexMeasureNs1492.convex_measure_prop_of_log_inj_lem_14
  obtain ⟨C₃, c₃, core_arithmetic_prop_lem_2620⟩ := CombinatoricsGraphNs390.convex_measure_prop_of_log_inj_lem_16
  obtain ⟨c₄, h_step_hyp_54050⟩ := ConvexMeasureNs932.convex_measure_prop_lem_778
  obtain ⟨h_step_hyp_20200, hfac⟩ := ConvexMeasureNs1966.convex_measure_le_lem_250 (C₁ + 1)
  refine ⟨C₁ + C₃, c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 h_step_hyp_45532 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 R hR1 h_le_hyp_668 N₁ _ hN₁
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [h_step_hyp_45532.core_arithmetic_le_lem_686]
  obtain ⟨h_le_hyp_6734, h_sum_hyp_8⟩ := hfac _ (by omega) sc g hE ε Θ r κ m N ϖ i₀ kl val_fld_1420 _ h_step_hyp_45532
  have h_eq_hyp_7168 : Θ ^ c₁ ≤ sc.T := (h_step_hyp_45532.mono le_rfl (by omega : c₁ ≤ c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200)).prop_fld_538
  have h_le_hyp_12870 : (ϖ : ℝ) * Θ ^ C₁ ≤ R := le_trans (convex_measure_le_lem_3250 ϖ h_le_hyp_10286 (by omega)) hR1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) h_eq_hyp_7168
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_step_hyp_49914 : (1 : ℝ≥0) ≤ ϖ := by
    have h : (1 : ℝ) ≤ ϖ := le_trans val_fld_5822 h_le_hyp_6734
    exact_mod_cast h
  have hz : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := fun v =>
    core_arithmetic_prop_lem_2620 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl val_fld_1420 _ h_step_hyp_45532 (by omega) 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 R hR1 v
  have hp := h_step_hyp_54050 _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl val_fld_1420 _ h_step_hyp_45532 N₁
  have hle : ∀ v, Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (m : ℝ≥0))
      (ConvexMeasureNs1482.tendstoDef sc 5) := fun v =>
    hfl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl val_fld_1420 _ h_step_hyp_45532 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 N₁ hN₁ v
  have key := h_eq_hyp_4572 w sc g (hE.mono (by omega)) Θ h_step_hyp_45532.core_arithmetic_le_lem_686 h_eq_hyp_7168 ϖ R h_step_hyp_49914 h_le_hyp_12870 h_le_hyp_668
    (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (fun v => convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) (m : ℝ≥0) (ConvexMeasureNs1482.tendstoDef sc 5) hle
    (convex_measure_le_lem_1566 sc 5) h_le_hyp_6734 (sc.T)⁻¹ (inv_nonneg.mpr val_fld_2864.le) (by rw [inv_mul_cancel₀ val_fld_2864.ne']) hz hp
  refine Le.core_arithmetic_le_lem_78 key ?_
  push_cast at h_sum_hyp_8
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs234
