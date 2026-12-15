module

public import Proofs.CoreArithmetic.ConvexMeasureNs2096ConvexMeasure462

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
open CoreArithmeticNs3666 Finset

theorem integral_le_of_integrable_lem_4 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM)

theorem inj_sum_exists_lem_2 (s : K) (ξ : FilteredRingGrading L.S) : (L.artin_galois_eventually_lem_124 s ξ).integrable_integral_eq_of_tendsto_lem = ξ.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ ξ

theorem convex_measure_prop_lem_20 {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : FilteredRingGrading L.S, (∀ s, L.artin_galois_eventually_lem_124 s H = (sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)) ∧ L.integralDef_50 H ≤ ENNReal.ofReal (sumDef_12 hM hc U).matrix_linear_le_lem_12 ∧
      ∀ (ξ : FilteredRingGrading L.S) (R : ℝ), 0 ≤ R → ConvexMeasureExactNs ξ R → L.integralDef_50 ξ ≠ ∞ →
        ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (U v)) (L.artin_galois_eventually_lem_124 (c v) ξ) - (L.integralDef_50 ξ).toReal ≤ tensorLiouvilleDef_126 ξ H := by
  obtain ⟨H, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_5466, IsPolyCoeffNatDegLePred6⟩ := L.hn (injDef_84 c hc U)
  have ev : ∀ s, L.artin_galois_eventually_lem_124 s H = (sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1) := fun s => FilteredRingGrading.ext (funext (matrix_linear_eq_of_mvpoly_poly_lem_12 s))
  refine ⟨H, ev, matrix_linear_eq_lem_5466, fun ξ R hR hξ fin => ?_⟩
  have mean : H.integrable_integral_eq_of_tendsto_lem = ∑ v, val (U v) := by rw [← inj_sum_exists_lem_2 L 0, ev, sum_eq_lem_1682]
  have node : ∀ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (U v)) (L.artin_galois_eventually_lem_124 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 (c v) ξ).step a)) (FilteredRingGrading.propIndicator (U v)) := fun v => by
    have := (L.convex_measure_iff_lem_138 (c v)).2 hξ
    rw [convex_measure_eq_lem_500, FilteredRingGrading.integral_eq_lem_346 hR this.1 this.2, FilteredRingGrading.convex_measure_eq_lem_3758]
  have val_fld_1504 := fun v => FilteredRingGrading.integrable_eq_lem_222 (L.artin_galois_eventually_lem_124 (c v) ξ) (FilteredRingGrading.propIndicator (U v)) (-R) R
  have h_eq_hyp_8130 := FilteredRingGrading.integrable_eq_lem_222 ξ H (-R) R
  have core_arithmetic_eq_lem_18882 : IntervalIntegrable (fun a => ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 (c v) ξ).step a)) (FilteredRingGrading.propIndicator (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => val_fld_1504 v).congr fun a _ => by simp
  have key := integral_le_of_integrable_lem_4 (by linarith) (core_arithmetic_eq_lem_18882.sub h_eq_hyp_8130) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := IsPolyCoeffNatDegLePred6 U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [FilteredRingGrading.convex_measure_eq_lem_1918, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub core_arithmetic_eq_lem_18882 h_eq_hyp_8130, intervalIntegral.integral_finsetSum fun v _ => val_fld_1504 v] at key
  rw [FilteredRingGrading.integral_eq_lem_346 hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, ConvexMeasureNs832.integralDef_50]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : FilteredRingGrading L.S}

def IsSumLtPred26 (L : ConvexMeasureNs832 M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : FilteredRingGrading L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.integrable_integral_eq_of_tendsto_lem + ϑ * (∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (L.artin_galois_eventually_lem_124 (ν (σ v)) ξ) - (L.integralDef_50 ξ).toReal)

theorem convex_measure_eq_lem_5774 (val_fld_2606 : 0 < ϑ) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) (ξ : FilteredRingGrading L.S) :
    (𝔼 σ : Fin (2 * r) → ι, IsSumLtPred26 L ν ϑ r z ξ σ) = L.convexMeasureDef_340 ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (L.artin_galois_eventually_lem_124 (ν (σ v)) ξ)) =
      𝔼 i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (L.artin_galois_eventually_lem_124 (ν i) ξ) := fun v =>
    core_arithmetic_le_lem_2540 (fun i => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (L.artin_galois_eventually_lem_124 (ν i) ξ)) v
  have IsConvexMeasureLePred64 : ∀ i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ) =
      -(r * ϑ) * ξ.integrable_integral_eq_of_tendsto_lem + ϑ * ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (L.artin_galois_eventually_lem_124 (ν i) ξ) := fun i => by
    rw [convex_measure_prop_of_sum_lem_56 val_fld_2606 (hz i), inj_sum_exists_lem_2]
    rfl
  simp only [IsSumLtPred26, ConvexMeasureNs832.convexMeasureDef_340, IsConvexMeasureLePred64, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem convex_measure_le_lem_4152 (hξ : ConvexMeasureExactNs ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : IsSumLtPred26 L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have norm_integral_eq_of_measurable_lem := convex_measure_le_lem_708 L.prop_fld_610 h₀ hξ
  have mean := (abs_le.1 ((abs_le_lem_1222 L.prop_fld_610 ξ).trans norm_integral_eq_of_measurable_lem)).1
  have sum_eq_lem_2612 := sum_le_card_nsmul univ (fun v => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (L.artin_galois_eventually_lem_124 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((abs_le_lem_462 hm _ _).trans ((L.convex_measure_le_lem_2888 _ ξ).trans_le norm_integral_eq_of_measurable_lem))
  rw [card_fin, nsmul_eq_mul] at sum_eq_lem_2612
  push_cast at sum_eq_lem_2612
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.integralDef_50 ξ).toReal_nonneg).trans sum_eq_lem_2612) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [IsSumLtPred26]
  linarith

theorem convex_measure_prop_lem_1348 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, ConvexMeasureExactNs (z i) (r * ϑ))
    (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) : ConvexMeasureExactNs ξ (r * ϑ) := by
  obtain ⟨val_fld_48, h', range⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν (show (0 : ℝ) < ϑ from val_fld_2606) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ val_fld_48 ≤ 0 := by simpa using hξ.IsSumZmodLePred8 h'
  rwa [dist_le_zero.1 this]

theorem convex_measure_le_of_inj_lem_8 (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) (range : ConvexMeasureExactNs ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : FilteredRingGrading L.S, (∀ s, L.artin_galois_eventually_lem_124 s Ξ = injDef_116 hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ matrixLinearDef_792 hM ν ϑ r z σ + norm_integral_eq_of_measurable_lem ξ ^ 2 - IsSumLtPred26 L ν ϑ r z ξ σ := by
  obtain ⟨H, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_5466, IsPolyCoeffNatDegLePred6⟩ := convex_measure_prop_lem_20 L h (convexMeasureDef_462 ϑ r z σ)
  have ev : ∀ s, L.artin_galois_eventually_lem_124 s ((ϑ • H).convex_measure_eq_lem_126 (-(r * ϑ))) = injDef_116 hM ν ϑ r z σ s := fun s => by
    rw [L.convex_measure_eq_lem_6750, L.abs_eq_lem_912, matrix_linear_eq_of_mvpoly_poly_lem_12, core_arithmetic_eq_of_inj_lem_84 hM h]
  refine ⟨_, ev, ?_⟩
  have convexMeasureDef_802 : L.integralDef_50 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top matrix_linear_eq_lem_5466
  have h_step_hyp_170 : L.integralDef_50 ((ϑ • H).convex_measure_eq_lem_126 (-(r * ϑ))) = ϑ * L.integralDef_50 H := by rw [L.convex_measure_le_lem_1510, L.abs_ne_zero_lem_36]
  have up := hξ.convex_measure_le_lem_3602 (ζ := (ϑ • H).convex_measure_eq_lem_126 (-(r * ϑ))) (h_step_hyp_170 ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top convexMeasureDef_802)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (convex_measure_le_lem_2296 _) matrix_linear_eq_lem_5466) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (IsPolyCoeffNatDegLePred6 ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : tensorLiouvilleDef_126 ((ϑ • H).convex_measure_eq_lem_126 (-(r * ϑ))) ξ = ϑ * tensorLiouvilleDef_126 ξ H + -(r * ϑ) * ξ.integrable_integral_eq_of_tendsto_lem := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_lem_1146, convex_measure_eq_lem_500]
  simp only [ConvexMeasureNs832.convexMeasureDef_340, ev, h_step_hyp_170, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [abs_le_lem_16, matrixLinearDef_792, ← ev 0, L.convex_measure_le_lem_2888, inj_eq_zero_lem_20 hM h, IsSumLtPred26]
  linarith

theorem inj_le_lem_2 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ))
    (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injDef_116 hM ν ϑ r z σ s) (L.artin_galois_eventually_lem_124 s ξ) ^ 2 ≤ err σ := by
  have range := convex_measure_prop_lem_1348 val_fld_2606 hν hπ (fun i => (hz i).2) hξ
  have sum_ne_zero_of_abs_lem : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injDef_116 hM ν ϑ r z σ s) (L.artin_galois_eventually_lem_124 s ξ) ^ 2 ≤
      matrixLinearDef_792 hM ν ϑ r z σ + norm_integral_eq_of_measurable_lem ξ ^ 2 - IsSumLtPred26 L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, h_step_hyp_60028⟩ := convex_measure_le_of_inj_lem_8 hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.convex_measure_iff_lem_216 s Ξ ξ) 2).trans h_step_hyp_60028
  refine ⟨fun σ => matrixLinearDef_792 hM ν ϑ r z σ + norm_integral_eq_of_measurable_lem ξ ^ 2 - IsSumLtPred26 L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * schemes_curves_prop_lem_1272 ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [schemes_curves_prop_lem_1272, h] using (sq_nonneg _).trans (sum_ne_zero_of_abs_lem σ h 0)
    · have := convex_measure_le_lem_4152 (ν := ν) (z := z) range σ
      simp only [schemes_curves_prop_lem_1272, h, ite_false, sum_eq_zero_of_inj_lem_2 hM h]
      linarith [sq_nonneg (norm_integral_eq_of_measurable_lem ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, convex_measure_eq_lem_5774 val_fld_2606 hz,
      hξ.convex_measure_eq_lem_2430]
    have h₁ := core_arithmetic_le_lem_1578 hM val_fld_2606 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3548 (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [schemes_curves_prop_lem_1272, h] using sum_ne_zero_of_abs_lem σ h s

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
