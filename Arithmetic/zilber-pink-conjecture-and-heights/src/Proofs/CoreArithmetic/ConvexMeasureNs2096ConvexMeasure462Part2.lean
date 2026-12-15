module

public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureNePart2
public import Proofs.CoreArithmetic.ConvexMeasureNs2096CoreArithmeticEqPart2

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
    injDef_116 hM ν ϑ r z σ s = (ϑ • (sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (s, 1)).convex_measure_eq_lem_126 (-(r * ϑ)) :=
  dite_eq_left h

omit [Fintype ι] in
theorem inj_eq_zero_lem_30 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injDef_116 hM ν ϑ r z σ s = 0 :=
  dite_eq_right h

omit [Fintype ι] in
theorem inj_eq_zero_lem_20 (h : Function.Injective (ν ∘ σ)) :
    injDef_38 hM ν ϑ r z σ = ϑ ^ 2 * (sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).matrix_linear_le_lem_12 := dite_eq_left h

omit [Fintype ι] in
theorem inj_eq_zero_lem_10 (h : ¬ Function.Injective (ν ∘ σ)) : injDef_38 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem core_arithmetic_eq_of_inj_lem_12 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    tensorLiouvilleDef_126 u (injDef_116 hM ν ϑ r z σ s) =
      -(r * ϑ) * u.integrable_integral_eq_of_tendsto_lem + ϑ * tensorLiouvilleDef_126 u ((sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (s, 1)) := by
  rw [core_arithmetic_eq_of_inj_lem_84 hM h, FilteredRingGrading.convex_measure_eq_lem_5708, convex_measure_eq_lem_5064]
  ring

omit [Fintype ι] in
theorem sum_eq_of_inj_lem_22 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem = -(r * ϑ) + ϑ * ∑ v, val (convexMeasureDef_462 ϑ r z σ v) := by
  have m : mass_2 (M.Sub Unit) = 1 := hM
  rw [core_arithmetic_eq_of_inj_lem_84 hM h, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.integral_le_lem_12, sum_eq_lem_1682, m]
  ring

omit [Fintype ι] in
theorem sum_eq_of_inj_lem_12 (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) ^ 2 =
      -(r * ϑ) * (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem +
        ϑ * (-(r * ϑ) * ∑ v, val (convexMeasureDef_462 ϑ r z σ v) +
          ϑ * norm_integral_eq_of_measurable_lem ((sumDef_12 hM h (convexMeasureDef_462 ϑ r z σ)).convex_measure_eq_lem_120 (s, 1)) ^ 2) := by
  have m : mass_2 (M.Sub Unit) = 1 := hM
  rw [sum_eq_of_inj_lem_22 hM h, ← convex_measure_eq_zero_lem_266 (injDef_116 hM ν ϑ r z σ s), core_arithmetic_eq_of_inj_lem_84 hM h, FilteredRingGrading.convex_measure_eq_lem_1172,
    FilteredRingGrading.convex_measure_eq_lem_5708, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6884, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.integral_le_lem_12, sum_eq_lem_1682, m]
  ring

omit [Fintype ι] in
theorem inj_abs_eq_lem_30 (σ : Fin (2 * r) → ι) (s : K) : ConvexMeasureExactNs (injDef_116 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [core_arithmetic_eq_of_inj_lem_84 hM h]
    rcases eq_or_ne ϑ 0 with rfl | val_fld_2606
    · simpa using (convex_measure_le_lem_2760 le_rfl : ConvexMeasureExactNs (0 : M.F) 0)
    have h_step_hyp_13212 : (0 : ℝ) < ϑ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 val_fld_2606)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_self, FilteredRingGrading.convex_measure_eq_lem_7182 val_fld_2606, zero_div]
      exact convex_measure_eq_lem_2896 hM h _ s
    · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 val_fld_2606]
      refine convex_measure_eq_lem_4352 hM h _ s ?_
      rw [lt_div_iff₀ h_step_hyp_13212]
      push_cast
      linarith
  · rw [inj_eq_zero_lem_30 hM h]
    exact convex_measure_le_lem_2760 (by positivity)

omit [Fintype ι] in
theorem inj_sum_le_lem_2 (σ : Fin (2 * r) → ι) (s : K) : norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) ≤ r * ϑ :=
  convex_measure_le_lem_708 hM (by positivity) (inj_abs_eq_lem_30 hM σ s)

omit [Fintype ι] in
theorem sum_le_of_inj_lem_26 (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ s) ^ 2 + injDef_38 hM ν ϑ r z σ ≤
      -(r * ϑ) * (injDef_116 hM ν ϑ r z σ s).integrable_integral_eq_of_tendsto_lem +
        ϑ * ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (injDef_116 hM ν ϑ r z σ (ν (σ v))) := by
  have key := mul_le_mul_of_nonneg_left (sum_le_lem_794 hM h (convexMeasureDef_462 ϑ r z σ) s)
    (sq_nonneg (ϑ : ℝ))
  simp only [Function.comp_apply] at key
  simp only [sum_eq_of_inj_lem_12 hM h, inj_eq_zero_lem_20 hM h, core_arithmetic_eq_of_inj_lem_12 hM h, FilteredRingGrading.convex_measure_eq_lem_3758, sum_add_distrib,
    ← mul_sum]
  nlinarith

omit [Fintype ι] in
theorem core_arithmetic_le_of_inj_lem_10 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injDef_116 hM ν ϑ r z (Function.update σ v i) s) (injDef_116 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  have d := convex_measure_le_of_inj_lem_6 hM h' (convexMeasureDef_462 ϑ r z (Function.update σ v i)) h (convexMeasureDef_462 ϑ r z σ) v
    (fun w hw => by simp [convexMeasureDef_462, Function.update_of_ne hw]) s
  rw [core_arithmetic_eq_of_inj_lem_84 hM h', core_arithmetic_eq_of_inj_lem_84 hM h, FilteredRingGrading.convex_measure_eq_lem_4590, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  nlinarith [ϑ.2]

open Classical in
def schemes_curves_prop_lem_1272 (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem core_arithmetic_le_lem_1402 (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) (injDef_116 hM ν ϑ r z (Function.update σ v i) s) -
             tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator U) (injDef_116 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * schemes_curves_prop_lem_1272 ν (Function.update σ v i) + r * ϑ * schemes_curves_prop_lem_1272 ν σ := by
  have bv (τ : Fin (2 * r) → ι) : (Function.Injective (ν ∘ τ) → schemes_curves_prop_lem_1272 ν τ = 0) ∧
      (¬ Function.Injective (ν ∘ τ) → schemes_curves_prop_lem_1272 ν τ = 1) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have hn (τ : Fin (2 * r) → ι) := abs_le.1 ((abs_le_lem_462 (L := M.Sub Unit) hM U _).trans
    (inj_sum_le_lem_2 (ν := ν) (ϑ := ϑ) (z := z) hM τ s))
  have hA := hn (Function.update σ v i)
  have hB := hn σ
  have h0 : (0 : ℝ) ≤ ϑ := ϑ.2
  by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    by_cases h : Function.Injective (ν ∘ σ)
  · have q := convex_measure_le_lem_486 (FilteredRingGrading.propIndicator U) (0 : M.F) (injDef_116 hM ν ϑ r z (Function.update σ v i) s)
      (injDef_116 hM ν ϑ r z σ s)
    have e := mul_le_mul (convex_measure_le_lem_1518 (L := M.Sub Unit) hM U)
      (core_arithmetic_le_of_inj_lem_10 (ϑ := ϑ) (z := z) hM v i h h' s) dist_nonneg zero_le_one
    rw [convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578] at q
    change _ ≤ norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator U) * _ at q
    rw [(bv _).1 h', (bv _).1 h]
    linarith
  · rw [inj_eq_zero_lem_30 hM h, convex_measure_eq_zero_lem_128, (bv _).1 h', (bv _).2 h]
    nlinarith
  · rw [inj_eq_zero_lem_30 hM h', convex_measure_eq_zero_lem_128, (bv _).2 h', (bv _).1 h]
    nlinarith
  · rw [inj_eq_zero_lem_30 hM h', inj_eq_zero_lem_30 hM h, convex_measure_eq_zero_lem_128, (bv _).2 h', (bv _).2 h]
    nlinarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem core_arithmetic_le_lem_3548 (hν : CoreArithmeticNs48 ν π) : (𝔼 σ : Fin (2 * r) → ι, schemes_curves_prop_lem_1272 ν σ) ≤ 2 * r ^ 2 * π := by
  refine (inj_le_lem_20 hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem core_arithmetic_le_lem_4056 (hν : CoreArithmeticNs48 ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (injDef_116 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z σ (ν i)))) ≤
        2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have first := core_arithmetic_eq_lem_21838
    (fun σ => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (injDef_116 hM ν ϑ r z σ (ν (σ v)))) v
  simp only [convexMeasureDef_462, Function.update_self] at first
  rw [expect_sub_distrib, ← first, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  have h0 : (0 : ℝ) ≤ r * ϑ := by positivity
  refine (expect_le_expect fun σ _ => expect_le_expect fun i _ =>
    core_arithmetic_le_lem_1402 hM v i (convexMeasureDef_528 ϑ r (z i) v) (ν i)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, core_arithmetic_eq_lem_21838 (schemes_curves_prop_lem_1272 ν) v]
  nlinarith [mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3548 (r := r) hν) h0]

def matrixLinearDef_792 (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  norm_integral_eq_of_measurable_lem (injDef_116 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 hM ν ϑ r z σ (ν i))) + injDef_38 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem sum_eq_zero_of_inj_lem_2 (h : ¬ Function.Injective (ν ∘ σ)) : matrixLinearDef_792 hM ν ϑ r z σ = 0 := by
  simp [matrixLinearDef_792, inj_eq_zero_lem_30 hM h, inj_eq_zero_lem_10 hM h, convex_measure_iff_lem_362, convex_measure_eq_zero_lem_128]

theorem sum_le_lem_1284 (val_fld_2606 : 0 < ϑ) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    matrixLinearDef_792 hM ν ϑ r z σ ≤
      ϑ * ∑ v, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (injDef_116 hM ν ϑ r z σ (ν (σ v))) -
        𝔼 i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · have key := sum_le_of_inj_lem_26 (ϑ := ϑ) (z := z) hM h 0
    have e : (𝔼 i, tensorLiouvilleDef_126 (z i) (injDef_116 hM ν ϑ r z σ (ν i))) =
        -(r * ϑ) * (injDef_116 hM ν ϑ r z σ 0).integrable_integral_eq_of_tendsto_lem +
          ϑ * ∑ v, 𝔼 i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (injDef_116 hM ν ϑ r z σ (ν i)) := by
      simp only [convex_measure_prop_of_sum_lem_56 (NNReal.coe_pos.2 val_fld_2606) (hz _), sum_eq_of_inj_lem_22 hM h, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, expect_sum_comm]
      rfl
    rw [matrixLinearDef_792, e, sum_sub_distrib, mul_sub]
    linarith
  · rw [sum_eq_zero_of_inj_lem_2 hM h]
    simp [inj_eq_zero_lem_30 hM h, convex_measure_eq_zero_lem_128]

theorem core_arithmetic_le_lem_1578 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLinearDef_792 hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => sum_le_lem_1284 hM val_fld_2606 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => core_arithmetic_le_lem_4056 hM hν v) ϑ.2).trans_eq ?_
  simp
  ring

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
