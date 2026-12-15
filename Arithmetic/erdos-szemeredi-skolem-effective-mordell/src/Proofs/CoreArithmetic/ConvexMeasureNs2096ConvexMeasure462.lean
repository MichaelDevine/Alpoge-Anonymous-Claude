module

public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureNe
public import Proofs.CoreArithmetic.ConvexMeasureNs2096CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
open CoreArithmeticNs3666 Finset

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass_2 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev convexMeasureDef_462 (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  convexMeasureDef_528 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem core_arithmetic_eq_of_inj_lem_84 (h : Function.Injective (ν ∘ σ)) (s : K) :
    injDef_116 hM ν ϑ r z σ s = (ϑ • (sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (s, 1)).convex_measure_eq_lem_126 (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem inj_eq_zero_lem_30 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injDef_116 hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem inj_eq_zero_lem_20 (h : Function.Injective (ν ∘ σ)) : injDef_38 hM ν ϑ r z σ = ϑ ^ 2 * (sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).matrix_linear_le_lem_12 :=
  dite_eq_left h
omit [Fintype ι] in
theorem inj_eq_zero_lem_10 (h : ¬ Function.Injective (ν ∘ σ)) : injDef_38 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem core_arithmetic_eq_of_inj_lem_12 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    tensorLiouvilleDef_126 u (injDef_116 hM ν ϑ r z σ s) = -(r * ϑ) * u.integrable_integral_eq_of_tendsto_lem + ϑ * tensorLiouvilleDef_126 u ((sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (s, 1)) := by
  rw [core_arithmetic_eq_of_inj_lem_84 hM h, FilteredRingGrading.convex_measure_eq_lem_5708, convex_measure_eq_lem_5064, add_comm]

omit [Fintype ι] in
theorem sum_eq_of_inj_lem_22 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem = -(r * ϑ) + ϑ * ∑ v, val (convexMeasureDef_462 ϑ r z σ v) := by
  have : mass_2 (M.Sub Unit) = 1 := hM
  rw [core_arithmetic_eq_of_inj_lem_84 hM h, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.integral_le_lem_12, sum_eq_lem_1682, this, mul_one, add_comm]

omit [Fintype ι] in
theorem sum_eq_of_inj_lem_12 (h : Function.Injective (ν ∘ σ)) (s : K) : norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem +
      ϑ * (-(r * ϑ) * ∑ v, val (convexMeasureDef_462 ϑ r z σ v) + ϑ * norm_integral_eq_of_measurable_lem ((sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (s, 1)) ^ 2) := by
  rw [← convex_measure_eq_zero_lem_266, core_arithmetic_eq_of_inj_lem_12 hM h, convex_measure_eq_lem_500, core_arithmetic_eq_of_inj_lem_12 hM h, sum_eq_lem_1682, convex_measure_eq_zero_lem_266]

omit [Fintype ι] in
theorem inj_abs_eq_lem_30 (σ : Fin (2 * r) → ι) (s : K) : ConvexMeasureExactNs (injDef_116 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [inj_eq_zero_lem_30 hM h]
    exact convex_measure_le_lem_2760 (by positivity)
  rw [core_arithmetic_eq_of_inj_lem_84 hM h]
  rcases eq_or_ne ϑ 0 with rfl | val_fld_2606
  · simpa [CoreArithmeticNs3666.zero_smul'] using convex_measure_le_lem_2760 (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 val_fld_2606, sub_self, zero_div, convex_measure_eq_lem_2896]
  · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 val_fld_2606, convex_measure_eq_lem_4352]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem inj_sum_le_lem_2 (σ : Fin (2 * r) → ι) (s : K) : norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) ≤ r * ϑ :=
  convex_measure_le_lem_708 hM (by positivity) (inj_abs_eq_lem_30 hM σ s)

omit [Fintype ι] in
theorem sum_le_of_inj_lem_26 (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) ^ 2 + injDef_38 hM ν ϑ r z σ ≤ -(r * ϑ) * (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem +
      ϑ * ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (injDef_116 hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (sum_le_lem_794 hM h (convexMeasureDef_462 ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [sum_eq_of_inj_lem_12 hM h, inj_eq_zero_lem_20 hM h, core_arithmetic_eq_of_inj_lem_12 hM h, FilteredRingGrading.convex_measure_eq_lem_3758, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem core_arithmetic_le_of_inj_lem_10 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injDef_116 hM ν ϑ r z (Function.update σ v i) s) (injDef_116 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [core_arithmetic_eq_of_inj_lem_84 hM h, core_arithmetic_eq_of_inj_lem_84 hM h', FilteredRingGrading.convex_measure_eq_lem_4590, CoreArithmeticNs3666.tensor_liouville_eq_lem_858, mul_comm]
  refine mul_le_mul_of_nonneg_right (convex_measure_le_of_inj_lem_6 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [convexMeasureDef_462, Function.update_of_ne hw]

open Classical in
def schemes_curves_prop_lem_1272 (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem core_arithmetic_le_lem_1402 (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) (injDef_116 hM ν ϑ r z (Function.update σ v i) s) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) (injDef_116 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * schemes_curves_prop_lem_1272 ν (Function.update σ v i) + r * ϑ * schemes_curves_prop_lem_1272 ν σ := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((abs_le_lem_462 hm U _).trans (inj_sum_le_lem_2 hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((abs_le_lem_462 hm U _).trans
    (inj_sum_le_lem_2 hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [schemes_curves_prop_lem_1272, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (convex_measure_le_lem_66 _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (convex_measure_le_lem_1518 hm U)).trans
      (core_arithmetic_le_of_inj_lem_10 hM v i h h' s))
  · rw [inj_eq_zero_lem_30 hM h', convex_measure_eq_zero_lem_128]; linarith
  · rw [inj_eq_zero_lem_30 hM h, convex_measure_eq_zero_lem_128]; linarith
  · rw [inj_eq_zero_lem_30 hM h, inj_eq_zero_lem_30 hM h', convex_measure_eq_zero_lem_128]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem core_arithmetic_le_lem_3548 (hν : CoreArithmeticNs48 ν π) : (𝔼 σ : Fin (2 * r) → ι, schemes_curves_prop_lem_1272 ν σ) ≤ 2 * r ^ 2 * π := by
  refine (inj_le_lem_20 hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem core_arithmetic_le_lem_4056 (hν : CoreArithmeticNs48 ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (injDef_116 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z (Function.update σ v i) (ν i)) -
        tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * schemes_curves_prop_lem_1272 ν (Function.update σ v i) + r * ϑ * schemes_curves_prop_lem_1272 ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => core_arithmetic_le_lem_1402 hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    core_arithmetic_eq_lem_21838 (schemes_curves_prop_lem_1272 ν) v] at step
  rw [expect_sub_distrib, ← core_arithmetic_eq_lem_21838 _ v]
  simp only [convexMeasureDef_462, Function.update_self]
  have := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3548 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def matrixLinearDef_792 (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 hM ν ϑ r z σ (ν i))) + injDef_38 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem sum_eq_zero_of_inj_lem_2 (h : ¬ Function.Injective (ν ∘ σ)) : matrixLinearDef_792 hM ν ϑ r z σ = 0 := by
  simp [matrixLinearDef_792, inj_eq_zero_lem_30 hM h, inj_eq_zero_lem_10 hM h, convex_measure_eq_zero_lem_128, convex_measure_iff_lem_362]

theorem sum_le_lem_1284 (val_fld_2606 : 0 < ϑ) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    matrixLinearDef_792 hM ν ϑ r z σ ≤ ϑ * ∑ v, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (injDef_116 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [sum_eq_zero_of_inj_lem_2 hM h, inj_eq_zero_lem_30 hM h, convex_measure_eq_zero_lem_128]
  have key := sum_le_of_inj_lem_26 hM (ϑ := ϑ) (z := z) h 0
  have IsConvexMeasureLePred64 : ∀ i, tensorLiouvilleDef_126 (z i) (injDef_116 hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (injDef_116 hM ν ϑ r z σ 0).integrable_integral_eq_of_tendsto_lem +
      ϑ * ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z σ (ν i)) := fun i => by
    rw [convex_measure_prop_of_sum_lem_56 val_fld_2606 (hz i), sum_eq_of_inj_lem_22 hM h, sum_eq_of_inj_lem_22 hM h]
    rfl
  simp only [matrixLinearDef_792, IsConvexMeasureLePred64, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem core_arithmetic_le_lem_1578 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLinearDef_792 hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => sum_le_lem_1284 hM val_fld_2606 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => core_arithmetic_le_lem_4056 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
