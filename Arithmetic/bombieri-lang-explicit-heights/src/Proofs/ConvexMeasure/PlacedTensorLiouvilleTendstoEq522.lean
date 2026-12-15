module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1422
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableSuppIntegral

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

private theorem tendsto_eq_lem_522 (ξ η : ConvexMeasureNs1422 Λ M) :
    Tendsto (fun s => tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s)) cofinite (𝓝 (tensorLiouvilleDef_126 ξ η)) :=
  FilteredRingGrading.tendsto_eq_lem_168 (L' := M.Sub Unit) (l := cofinite) ConvexMeasureNs1758.ev ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 ConvexMeasureNs1758.convex_measure_eq_lem_468
    (fun x y => ConvexMeasureNs1758.tendsto_eq_lem_8 x y) ξ η

namespace CoreArithmeticNs2430
variable (c c' : CoreArithmeticNs2430 M) (f : ℕ)
theorem convex_measure_eq_lem_1782 (s : OnePoint K) : (c.convexMeasureDef_74 Λ f).convex_measure_eq_lem_120 s = c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s)) := rfl
theorem convex_measure_eq_lem_408 : tensorLiouvilleDef_126 (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) = c.convexMeasureDef_492 c' :=
  tendsto_nhds_unique (tendsto_eq_lem_522 _ _)
    ((c.tendsto_eq_lem_602 c').comp (Function.LeftInverse.injective (Λ.abs_eq_lem_736 f)).tendsto_cofinite)
theorem convex_measure_eq_lem_1866 (s : OnePoint K) (z : M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) = c.convex_measure_le_lem_46 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (MatrixLinearNs1896.const S).convexMeasureDef_384 Λ f s z = ConvexMeasureNs1758.convex_measure_le_lem_46 s z (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) := fun S => by
    rw [← ConvexMeasureNs1758.convex_measure_eq_lem_1518 s z f _ (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1, ConvexMeasureNs2050.convex_measure_eq_lem_7002 rfl]
  have top : ConvexMeasureNs1758.convex_measure_le_lem_46 s z (⊤ : ConvexMeasureNs1758 Λ M) = z.integrable_integral_eq_of_tendsto_lem := by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_lem_2104]
  have step : ∀ a, ConvexMeasureNs1758.convex_measure_le_lem_46 s z ((c.convexMeasureDef_74 Λ f).step a) = (c.step a).convexMeasureDef_384 Λ f s z := fun a =>
    ConvexMeasureNs1758.convex_measure_eq_lem_1518 s z f _ (c.deg a)
  have int := ConvexMeasureNs2050.integrable_supp_integral_eq_lem c (·.convexMeasureDef_384 Λ f s z) (by rw [const, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578])
  rw [const, ConvexMeasureNs1758.convex_measure_eq_lem_700] at int
  rw [ConvexMeasureNs1422.convex_measure_le_lem_46, FilteredRingGrading.integral_le_of_integrable_lem_6 (by simpa only [step] using int), CoreArithmeticNs2430.convex_measure_le_lem_46, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.core_arithmetic_le_lem_6550 f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, FilteredRingGrading.integral_le_lem_12, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, MatrixLinearNs1896.convexMeasureDef_384]
theorem convex_measure_le_lem_2638 : (c.convexMeasureDef_74 Λ f).ConvexMeasureNs310 ∧ (c.convexMeasureDef_74 Λ f).matrix_linear_le_lem_12 ≤ c.matrix_linear_le_lem_12 / Λ.Q f := by
  have le : (c.convexMeasureDef_74 Λ f).PolynomialRingsNs64 ≤ ENNReal.ofReal (c.matrix_linear_le_lem_12 / Λ.Q f) := by
    rw [CoreArithmeticNs2430.matrix_linear_le_lem_12, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((ConvexMeasureNs2050.integrable_mono_eq_lem c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).tendsto_le_lem_40 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => ConvexMeasureNs1758.core_arithmetic_le_lem_900 f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.tendsto_le_lem_40 (Λ.Q f).coe_nonneg) le⟩
end CoreArithmeticNs2430
namespace ConvexMeasureNs1422
variable (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (z z' : M.F)
theorem log_eventually_lem_42 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε ∧ dist η (c'.convexMeasureDef_74 Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((ConvexMeasureNs2050.convex_measure_le_lem_2268 ξ hε).and (ConvexMeasureNs2050.convex_measure_le_lem_2268 η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem convex_measure_le_lem_100 (h : ξ.ConvexMeasureNs310) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε ∧ c.matrix_linear_le_lem_12 / Λ.Q f ≤ ξ.matrix_linear_le_lem_12 + ε :=
  ((eventually_ge_atTop f₀).and (ConvexMeasureNs2050.convex_measure_le_lem_4216 h hε)).exists
theorem convex_measure_le_of_tendsto_lem_26 (x : ℕ → ConvexMeasureNs1422 Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.PolynomialRingsNs64 ≤ liminf (fun n => (x n).PolynomialRingsNs64) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (ConvexMeasureNs2050.convex_measure_eq_lem_1296 ξ c hc)).mono fun _ => le_of_lt)
theorem convex_measure_eq_lem_6362 : (ξ.convex_measure_eq_lem_120 s).schemes_curves_eq_lem_2 = ξ.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 ..
theorem convex_measure_eq_lem_4080 : norm_integral_eq_of_measurable_lem (ξ.convex_measure_eq_lem_120 s) = norm_integral_eq_of_measurable_lem ξ := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ξ).2
theorem convex_measure_le_lem_1786 (a : ℝ≥0) : (a • ξ).convex_measure_eq_lem_120 s = a • ξ.convex_measure_eq_lem_120 s := FilteredRingGrading.convex_measure_eq_zero_lem_1044 ..
theorem convex_measure_le_lem_186 : tensorLiouvilleDef_126 ξ η ≤ tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s) := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ η).1
theorem core_arithmetic_le_lem_2512 : dist (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s) ≤ dist ξ η :=
  ((FilteredRingGrading.convex_measure_eq_lem_5148 (ConvexMeasureNs1758.ev s) (ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s) (ConvexMeasureNs1758.convex_measure_eq_lem_468 s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendsto_eq_lem_522 : Tendsto (fun s => tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s)) cofinite (𝓝 (tensorLiouvilleDef_126 ξ η)) :=
  ConvexMeasureNs2026.tendsto_eq_lem_522 ξ η
theorem convex_measure_eq_lem_4980 (h : tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s) ≤ tensorLiouvilleDef_126 ξ η) : convex_measure_eq_lem_120 (ξ ⊞₂ η) s = ξ.convex_measure_eq_lem_120 s ⊞₂ η.convex_measure_eq_lem_120 s :=
  FilteredRingGrading.convex_measure_eq_lem_5756 _ _ _ ξ η (h.antisymm (convex_measure_le_lem_186 ξ η s))
theorem convex_measure_eq_lem_374 (h : ∀ s, ξ.convex_measure_eq_lem_120 s = η.convex_measure_eq_lem_120 s) : ξ = η :=
  FilteredRingGrading.ext (funext fun a => ConvexMeasureNs1758.ext fun s => congrArg (·.step a) (h s))
theorem convex_measure_eq_lem_5472 : (IsAbelianHeightsLePred24 Λ z).convex_measure_eq_lem_120 s = z := rfl
theorem convex_measure_eq_lem_4082 : tensorLiouvilleDef_126 (IsAbelianHeightsLePred24 Λ z) (IsAbelianHeightsLePred24 Λ z') = tensorLiouvilleDef_126 z z' := FilteredRingGrading.convex_measure_eq_lem_206 _ _ _ ConvexMeasureNs1758.convex_measure_eq_lem_7218 z z'
theorem convex_measure_eq_zero_lem_714 (a : ℝ≥0) : IsAbelianHeightsLePred24 Λ (a • z) = a • IsAbelianHeightsLePred24 Λ z := FilteredRingGrading.convex_measure_eq_zero_lem_1044 ..
theorem convex_measure_eq_zero_lem_86 : (IsAbelianHeightsLePred24 Λ z).PolynomialRingsNs64 = 0 := (lintegral_congr fun a => ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 (z.step a)).trans lintegral_zero
end ConvexMeasureNs1422
end ConvexMeasureNs2026
end PlacedTensorLiouville
