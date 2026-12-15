import Proofs.ConvexMeasure.ConvexMeasureNs548ConvexMeasureMem
import Proofs.ConvexMeasure.ConvexMeasureNs548ConvexMeasureMeasurable

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs548

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

omit [TopologicalSpace X] in
private theorem fin_place_log_sum_exists_lem_2 {g h : X → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) : U.mass_2 g ≤ U.mass_2 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hle x

omit [TopologicalSpace X] in
private theorem matrix_linear_eq_lem_2422 {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.mass_2 (fun x => c * g x) = c * U.mass_2 g := by
  simp only [MatrixLinearNs626.mass_2, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ hc

private theorem norm_le_lem_454 (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ zero_le (nnnorm_add_le a b) 2).trans add_sq_le
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

private theorem measurable_norm_eq_of_cont_lem_2 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) :
    Measurable (U.Ω.domRestrict fun x => ‖f x‖ₑ ^ 2 * w x) :=
  (((sh n X U hU).2.2.2.2.2.1 f hf).domRestrict.measurable.enorm.pow_const 2).mul hw.domRestrict.measurable

theorem submodule_eq_lem_214 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) :
    (Submodule.span ℂ (U.submoduleDef_2 w) : Set (X → ℂ)) = U.submoduleDef_2 w := by
  borelize ↥U.Ω
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨convex_measure_eq_lem_2010 0, fun _ _ => rfl, by simp [MatrixLinearNs626.mass_2]⟩
  | add f g _ _ hf hg =>
    refine ⟨matrix_linear_eq_lem_4098 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx], ?_⟩
    calc U.mass_2 (fun x => ‖(f + g) x‖ₑ ^ 2 * w x)
        ≤ U.mass_2 (fun x => 2 * (‖f x‖ₑ ^ 2 * w x + ‖g x‖ₑ ^ 2 * w x)) := fin_place_log_sum_exists_lem_2 fun x => by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left (norm_le_lem_454 _ _) _
      _ = 2 * (U.mass_2 (fun x => ‖f x‖ₑ ^ 2 * w x) + U.mass_2 fun x => ‖g x‖ₑ ^ 2 * w x) := by
          rw [matrix_linear_eq_lem_2422 ENNReal.ofNat_ne_top]
          simp only [MatrixLinearNs626.mass_2, ENNReal.tsum_add]
          rw [lintegral_add_left (convex_measure_prop_of_measurable_sum_lem_2 sh hU (measurable_norm_eq_of_cont_lem_2 sh hU hw hf.1))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)
  | smul c f _ hf =>
    refine ⟨schemes_curves_prop_of_matrix_lem_10 (convex_measure_eq_lem_2010 c) hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [matrix_linear_eq_lem_2422 hc]
    exact ENNReal.mul_lt_top hc.lt_top hf.2.2

theorem submodule_abs_eq_lem_26 (φ : X → ℝ) : (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 φ) : Set (X → ℂ)) = U.core_arithmetic_eq_lem_244 φ := by
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨convex_measure_eq_lem_2010 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, core_arithmetic_eq_zero_lem_46, C, hC⟩ := hf
    obtain ⟨hg, hg0, D, hD⟩ := hg
    refine ⟨matrix_linear_eq_lem_4098 hf hg, fun x hx => by simp [core_arithmetic_eq_zero_lem_46 x hx, hg0 x hx], 2 * (C + D), fun x hx => ?_⟩
    calc ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := add_sq_le
      _ ≤ 2 * (C + D) * Real.exp (φ x) := by linarith [hC x hx, hD x hx]
  | smul c f _ hf =>
    obtain ⟨hf, core_arithmetic_eq_zero_lem_46, C, hC⟩ := hf
    refine ⟨schemes_curves_prop_of_matrix_lem_10 (convex_measure_eq_lem_2010 c) hf, fun x hx => by simp [core_arithmetic_eq_zero_lem_46 x hx], ‖c‖ ^ 2 * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

theorem exp_lt_lem_6 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) :
    U.mass_2 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤ := by
  have hr : (Module.finrank ℝ (Space2 n) : ℝ) < 2 * (n + 1) := by
    have : Module.finrank ℝ (Space2 n) = n * 2 := by simp [Module.finrank_pi_fintype]
    rw [this]
    push_cast
    linarith
  have hint := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Space2 n))) hr).lintegral_lt_top
  refine lt_of_le_of_lt (fin_place_log_sum_exists_lem_2 fun x => ?_) ((integral_le_lem_160 sh hU _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [MatrixLinearNs626.α, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (cont_lt_lem_10 _),
    show -(2 * (n + 1 : ℝ)) / 2 = -(n + 1) by ring]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  linarith [norm_le_lem_1186 (U.p x)]

end ConvexMeasureNs548

open ConvexMeasureNs548 in
theorem convex_measure_ne_zero_lem_88 : IsPolynomialRingsEqPred1240 := by
  intro sh n X _ U hU
  refine ⟨⟨convex_measure_eq_lem_134 hU, convex_measure_eq_lem_50 sh hU, convex_measure_eq_lem_64 hU, ?_⟩,
    fun w hw => submodule_eq_lem_214 sh hU hw, submodule_abs_eq_lem_26, exp_lt_lem_6 sh hU⟩
  intro _ _
  obtain ⟨μ, hμ⟩ := integrable_integral_eq_of_convex_tendsto_lem sh hU
  exact ⟨μ, convex_measure_finite_of_measurable_integral_lem sh hU hμ, convex_measure_prop_of_measurable_integral_lem sh hU hμ,
    fun g hg => ⟨convex_measure_prop_of_measurable_sum_lem_2 sh hU hg, hμ g hg⟩⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
