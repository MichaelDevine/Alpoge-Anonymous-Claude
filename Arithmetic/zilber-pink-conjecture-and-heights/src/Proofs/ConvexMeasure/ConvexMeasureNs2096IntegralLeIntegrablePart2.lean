module

public import Proofs.CoreArithmetic.ConvexMeasureNs2096ConvexMeasure462Part2

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
open CoreArithmeticNs3666 Finset

theorem integral_le_of_integrable_lem_4 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞)
    (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) : ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf)]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hg ?_)
  exact (lintegral_mono fun t => h t).trans (setLIntegral_le_lintegral _ _)

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM)

theorem inj_sum_exists_lem_2 (s : K) (ξ : FilteredRingGrading L.S) : (L.artin_galois_eventually_lem_124 s ξ).integrable_integral_eq_of_tendsto_lem = ξ.integrable_integral_eq_of_tendsto_lem := FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ ξ

theorem convex_measure_prop_lem_20 {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : FilteredRingGrading L.S, (∀ s, L.artin_galois_eventually_lem_124 s H = (sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1)) ∧
      L.integralDef_50 H ≤ ENNReal.ofReal (sumDef_12 hM hc U).matrix_linear_le_lem_12 ∧
      ∀ (ξ : FilteredRingGrading L.S) (R : ℝ), 0 ≤ R → ConvexMeasureExactNs ξ R → L.integralDef_50 ξ ≠ ∞ →
        ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (U v)) (L.artin_galois_eventually_lem_124 (c v) ξ) - (L.integralDef_50 ξ).toReal ≤ tensorLiouvilleDef_126 ξ H := by
  obtain ⟨H, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_5466, hip⟩ := L.hn (injDef_84 c hc U)
  have ev : ∀ s, L.artin_galois_eventually_lem_124 s H = (sumDef_12 hM hc U).convex_measure_eq_lem_120 (s, 1) := fun s => FilteredRingGrading.ext (funext (matrix_linear_eq_of_mvpoly_poly_lem_12 s))
  refine ⟨H, ev, matrix_linear_eq_lem_5466, fun ξ R hR hξ fin => ?_⟩
  have tensorLiouvilleDef_52 : ∀ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (U v)) (L.artin_galois_eventually_lem_124 (c v) ξ) = -R * val (U v) +
      ∫ a in -R..R, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 (c v) ξ).step a)) (FilteredRingGrading.propIndicator (U v)) := fun v => by
    have hr := (L.convex_measure_iff_lem_138 (c v)).2 hξ
    rw [convex_measure_eq_lem_500, FilteredRingGrading.integral_eq_lem_346 hR hr.1 hr.2, FilteredRingGrading.convex_measure_eq_lem_3758]
  have i₁ : ∀ v, IntervalIntegrable (fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 (c v) ξ).step a)) (FilteredRingGrading.propIndicator (U v)))
      volume (-R) R := fun v => FilteredRingGrading.integrable_eq_lem_222 _ _ _ _
  have i₂ : IntervalIntegrable (fun a => ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 (c v) ξ).step a)) (FilteredRingGrading.propIndicator (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => i₁ v).congr fun a _ => by simp
  have i₃ := FilteredRingGrading.integrable_eq_lem_222 ξ H (-R) R
  have key := integral_le_of_integrable_lem_4 (by linarith : -R ≤ R) (g := fun a => L.dg (ξ.step a))
    (f := fun a => ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 (c v) ξ).step a)) (FilteredRingGrading.propIndicator (U v)) -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (ξ.step a)) H) (i₂.sub i₃) fin fun a => by
    by_cases hx : L.dg (ξ.step a) = ∞
    · simp [hx]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hip U c (fun _ => rfl) (fun _ => rfl) (ξ.step a) hx
    simp only [FilteredRingGrading.convex_measure_eq_lem_1918, inf_comm] at this ⊢
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub i₂ i₃,
    intervalIntegral.integral_finsetSum fun v _ => i₁ v] at key
  change _ ≤ (L.integralDef_50 ξ).toReal at key
  rw [FilteredRingGrading.integral_eq_lem_346 hR hξ.1 hξ.2, ← inj_sum_exists_lem_2 L 0, ev, sum_eq_lem_1682]
  simp only [tensorLiouvilleDef_52, sum_add_distrib, ← mul_sum]
  exact sub_le_iff_le_add'.2 (by linarith [key])

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ}
  {z : ι → M.F} {ξ : FilteredRingGrading L.S}

def IsSumLtPred26 (L : ConvexMeasureNs832 M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : FilteredRingGrading L.S)
    (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.integrable_integral_eq_of_tendsto_lem + ϑ * (∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (L.artin_galois_eventually_lem_124 (ν (σ v)) ξ) - (L.integralDef_50 ξ).toReal)

theorem convex_measure_eq_lem_5774 (val_fld_2606 : 0 < ϑ) (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) (ξ : FilteredRingGrading L.S) :
    (𝔼 σ : Fin (2 * r) → ι, IsSumLtPred26 L ν ϑ r z ξ σ) = L.convexMeasureDef_340 ν ϑ z ξ := by
  have IsConvexMeasureLePred64 : ∀ i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ) = -(r * ϑ) * ξ.integrable_integral_eq_of_tendsto_lem +
      ϑ * ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (L.artin_galois_eventually_lem_124 (ν i) ξ) := fun i => by
    rw [convex_measure_prop_of_sum_lem_56 val_fld_2606 (hz i), inj_sum_exists_lem_2]; rfl
  have node : ∀ v : Fin (2 * r), (𝔼 σ : Fin (2 * r) → ι, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v))
      (L.artin_galois_eventually_lem_124 (ν (σ v)) ξ)) = 𝔼 i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (L.artin_galois_eventually_lem_124 (ν i) ξ) :=
    fun v => core_arithmetic_le_lem_2540 (fun i => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_528 ϑ r (z i) v)) (L.artin_galois_eventually_lem_124 (ν i) ξ)) v
  simp only [IsSumLtPred26, ConvexMeasureNs832.convexMeasureDef_340, IsConvexMeasureLePred64, mul_sub, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, Fintype.expect_const, expect_sum_comm, node]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem convex_measure_le_lem_4152 (hξ : ConvexMeasureExactNs ξ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    IsSumLtPred26 L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  have hn : norm_integral_eq_of_measurable_lem ξ ≤ r * ϑ := convex_measure_le_lem_708 L.prop_fld_610 (by positivity) hξ
  have h₁ := (abs_le.1 ((abs_le_lem_1222 L.prop_fld_610 ξ).trans hn)).1
  have h₂ : ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (convexMeasureDef_462 ϑ r z σ v)) (L.artin_galois_eventually_lem_124 (ν (σ v)) ξ) ≤ 2 * r * (r * ϑ) := by
    refine (Finset.sum_le_sum fun v _ => (le_abs_self _).trans ((abs_le_lem_462 hm _ _).trans
      ((L.convex_measure_le_lem_2888 _ ξ).le.trans hn))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h₃ := mul_le_mul_of_nonneg_left (by linarith [(L.integralDef_50 ξ).toReal_nonneg] :
    _ - (L.integralDef_50 ξ).toReal ≤ 2 * r * (r * ϑ)) ϑ.coe_nonneg
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ r * ϑ)
  have h₅ : -(r * ϑ) * ξ.integrable_integral_eq_of_tendsto_lem ≤ ((r : ℝ) * ϑ) ^ 2 := by nlinarith [h₄]
  have h₆ : (ϑ : ℝ) * (2 * r * (r * ϑ)) = 2 * ((r : ℝ) * ϑ) ^ 2 := by ring
  rw [IsSumLtPred26]
  linarith

theorem convex_measure_prop_lem_1348 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, ConvexMeasureExactNs (z i) (r * ϑ)) (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) : ConvexMeasureExactNs ξ (r * ϑ) := by
  have h_step_hyp_13212 : (0 : ℝ) < ϑ := val_fld_2606
  obtain ⟨ζ, hζ, hr⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν h_step_hyp_13212 (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hπ h_step_hyp_13212.le]) z hz
  have := hξ.IsSumZmodLePred8 hζ
  simp only [dist_self, expect_const_zero] at this
  rwa [dist_le_zero.1 this]

theorem convex_measure_le_of_inj_lem_8 (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) (range : ConvexMeasureExactNs ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : FilteredRingGrading L.S, (∀ s, L.artin_galois_eventually_lem_124 s Ξ = injDef_116 hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ matrixLinearDef_792 hM ν ϑ r z σ + norm_integral_eq_of_measurable_lem ξ ^ 2 - IsSumLtPred26 L ν ϑ r z ξ σ := by
  obtain ⟨H, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_5466, hip⟩ := convex_measure_prop_lem_20 L h (convexMeasureDef_462 ϑ r z σ)
  have ev : ∀ s, L.artin_galois_eventually_lem_124 s ((ϑ • H).convex_measure_eq_lem_126 (-(r * ϑ))) = injDef_116 hM ν ϑ r z σ s := fun s => by
    rw [ConvexMeasureNs832.convex_measure_eq_lem_6750, ConvexMeasureNs832.abs_eq_lem_912, matrix_linear_eq_of_mvpoly_poly_lem_12, core_arithmetic_eq_of_inj_lem_84 hM h]
  refine ⟨_, ev, ?_⟩
  have hH : L.integralDef_50 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top matrix_linear_eq_lem_5466
  have A := hξ.convex_measure_le_lem_3602 (ζ := (ϑ • H).convex_measure_eq_lem_126 (-(r * ϑ))) (by
    rw [ConvexMeasureNs832.convex_measure_le_lem_1510, ConvexMeasureNs832.abs_ne_zero_lem_36]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hH)
  have lift := mul_le_mul_of_nonneg_left (hip ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have deg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (convex_measure_le_lem_2296 _) matrix_linear_eq_lem_5466)
    (sq_nonneg (ϑ : ℝ))
  simp only [ConvexMeasureNs832.convexMeasureDef_340, ev, ConvexMeasureNs832.convex_measure_le_lem_1510, ConvexMeasureNs832.abs_ne_zero_lem_36, ENNReal.toReal_mul,
    ENNReal.coe_toReal, FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_lem_1146] at A
  rw [abs_le_lem_16, FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_lem_1146, ← L.convex_measure_le_lem_2888 0, ev, matrixLinearDef_792, IsSumLtPred26,
    inj_eq_zero_lem_20 hM h, convex_measure_eq_lem_500 H]
  rw [convex_measure_eq_lem_500 H] at A
  simp only [Function.comp] at lift
  nlinarith

theorem inj_le_lem_2 (val_fld_2606 : 0 < ϑ) (hν : CoreArithmeticNs48 ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, IsConvexMeasureEqPred84 (z i) ϑ (r * ϑ)) (hξ : L.ConvexMeasureNs24 ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (injDef_116 hM ν ϑ r z σ s) (L.artin_galois_eventually_lem_124 s ξ) ^ 2 ≤ err σ := by
  have range := convex_measure_prop_lem_1348 val_fld_2606 hν hπ (fun i => (hz i).2) hξ
  refine ⟨fun σ => matrixLinearDef_792 hM ν ϑ r z σ + norm_integral_eq_of_measurable_lem ξ ^ 2 - IsSumLtPred26 L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * schemes_curves_prop_lem_1272 ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · obtain ⟨Ξ, -, hd⟩ := convex_measure_le_of_inj_lem_8 hξ range h
      simp only [schemes_curves_prop_lem_1272, h, ite_true, mul_zero, add_zero]
      exact (sq_nonneg _).trans hd
    · simp only [schemes_curves_prop_lem_1272, h, ite_false, mul_one, sum_eq_zero_of_inj_lem_2 hM h]
      nlinarith [convex_measure_le_lem_4152 (ν := ν) (z := z) range σ, sq_nonneg (norm_integral_eq_of_measurable_lem ξ)]
  · have e := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3548 (r := r) hν)
      (by positivity : (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2)
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
      convex_measure_eq_lem_5774 val_fld_2606 hz, hξ.convex_measure_eq_lem_2430]
    nlinarith [core_arithmetic_le_lem_1578 hM val_fld_2606 hν hz]
  · obtain ⟨Ξ, matrix_linear_eq_of_mvpoly_poly_lem_12, hd⟩ := convex_measure_le_of_inj_lem_8 hξ range h
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12 s]
    refine (pow_le_pow_left₀ dist_nonneg (L.convex_measure_iff_lem_216 s Ξ ξ) 2).trans (hd.trans_eq ?_)
    simp [schemes_curves_prop_lem_1272, h]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
