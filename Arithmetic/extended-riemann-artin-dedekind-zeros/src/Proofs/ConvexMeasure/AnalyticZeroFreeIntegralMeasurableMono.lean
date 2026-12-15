module
public import Mathlib

@[expose] public section

namespace AnalyticZeroFree

open MeasureTheory

theorem integral_prop_of_measurable_mono_lem {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (core_arithmetic_eq_zero_lem_46 : ∀ μ, 0 ≤ f μ) (matrix_eq_lem_224 : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (h_lt_hyp_1162 : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Set.Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Set.Ioi 0)) (h_deriv_ne_zero_hyp_6 : ∀ μ ∈ Set.Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (h_mem_hyp_3904 : β ≤ H) (hh : 0 < h) (discrLogAbsDef_4 : h ≤ H) (hP : 2 ≤ P) (h_le_hyp_12056 : 4 * H / P ≤ h) (val_fld_2606 : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * Real.log (H / β) ≤
      (∫ μ in Set.Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Set.Ioc h H, min μ s / μ) -
        s * Real.log P := by
  have hP0 : 0 < P := by linarith
  have h_ne_zero_hyp_280 : 0 < H := lt_of_lt_of_le hh discrLogAbsDef_4
  have core_arithmetic_le_lem_1142 : 0 ≤ n := (core_arithmetic_eq_zero_lem_46 0).trans (matrix_eq_lem_224 0)
  have h_le_hyp_12176 : 0 ≤ ϑ * Real.log (H / β) := mul_nonneg val_fld_2606 (Real.log_nonneg ((one_le_div hβ).2 h_mem_hyp_3904))
  set a := H / P with h_step_hyp_7092
  set b := 4 * h / P with h_step_hyp_47810
  have ha0 : 0 < a := div_pos h_ne_zero_hyp_280 hP0
  have polynomial_rings_eq_lem_496 : 0 < b := div_pos (by linarith) hP0
  have h_step_hyp_50878 : 4 * a ≤ h := by
    have := h_le_hyp_12056
    rw [mul_div_assoc] at this
    exact this
  have h_mem_hyp_2864 : a ≤ h := by linarith
  have h_mem_hyp_4096 : a ≤ H := le_trans h_mem_hyp_2864 discrLogAbsDef_4
  have h_step_hyp_23492 : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 h_le_hyp_12056
    nlinarith [mul_le_mul_of_nonneg_right discrLogAbsDef_4 hP0.le]
  have h_tendsto_hyp_68 : b ≤ h := by
    rw [h_step_hyp_47810, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [h_step_hyp_47810]; ring
  have h_le_hyp_9322 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ ∧ de μ ≤ μ * f μ := fun μ h1 h2 => h_deriv_ne_zero_hyp_6 μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 =>
    hde (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le h2)) h2
  have h_step_hyp_20748 : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(h_le_hyp_9322 μ h1 h2).2, matrix_eq_lem_224 μ]
  have log_height_le_lem_108 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 =>
    div_nonneg (h_le_hyp_9322 μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (h_le_hyp_9322 a ha0 h_mem_hyp_4096).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ => de μ / μ) (Set.Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ => n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Set.Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (log_height_le_lem_108 μ hμ.1 hμ.2)]
      exact h_step_hyp_20748 μ hμ.1 hμ.2
  have h_integrable_le_hyp : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ => de μ / μ) volume u v :=
    fun u v hu huv core_arithmetic_eq_lem_15176 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Set.Ioc_subset_Ioc hu core_arithmetic_eq_lem_15176))
  have hIm : IntegrableOn (fun μ => min (μ * f μ) s / μ) (Set.Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      have h0 : 0 < μ := polynomial_rings_eq_lem_496.trans hμ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (core_arithmetic_eq_zero_lem_46 μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, matrix_eq_lem_224 μ]
  have h_measurable_hyp_32 : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ => min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv core_arithmetic_eq_lem_15176 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Set.Ioc_subset_Ioc hu core_arithmetic_eq_lem_15176))
  have h_step_hyp_6534 : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ => c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have h_step_hyp_30842 : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * Real.log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ => c / μ) = fun μ => c * μ⁻¹ from funext fun μ => div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le h_tendsto_hyp_68,
    ← intervalIntegral.integral_of_le discrLogAbsDef_4]
  rcases hs with hsB | ⟨h_ne_zero_hyp_1822, h_step_hyp_30578⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 => by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (h_le_hyp_9322 μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * Real.log (H / h) := by
      rw [← h_step_hyp_30842 s h H hh discrLogAbsDef_4]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Set.uIoc_of_le discrLogAbsDef_4] at hμ
      have h1 := hsμ μ (h_mem_hyp_2864.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have matrix_linear_eq_zero_lem_498 := intervalIntegral.integral_add_adjacent_intervals
        (h_integrable_le_hyp 0 b le_rfl polynomial_rings_eq_lem_496.le (hba.trans h_mem_hyp_4096)) (h_integrable_le_hyp b a polynomial_rings_eq_lem_496.le hba h_mem_hyp_4096)
      have sum_eq_lem_2458 := intervalIntegral.integral_add_adjacent_intervals
        (h_measurable_hyp_32 b a le_rfl hba h_mem_hyp_2864) (h_measurable_hyp_32 a h hba h_mem_hyp_2864 le_rfl)
      have matrix_linear_le_of_norm_lem_6 : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo polynomial_rings_eq_lem_496.le (h_integrable_le_hyp 0 b le_rfl polynomial_rings_eq_lem_496.le (hba.trans h_mem_hyp_4096))
          intervalIntegrable_const fun μ hμ => h_step_hyp_20748 μ hμ.1 (hμ.2.le.trans (hba.trans h_mem_hyp_4096))
      have matrix_linear_le_of_norm_lem_2 : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (h_integrable_le_hyp b a polynomial_rings_eq_lem_496.le hba h_mem_hyp_4096) (h_measurable_hyp_32 b a le_rfl hba h_mem_hyp_2864)
          fun μ hμ => by
            have h0 : 0 < μ := polynomial_rings_eq_lem_496.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (h_le_hyp_9322 μ h0 (hμ.2.le.trans h_mem_hyp_4096)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have core_arithmetic_le_lem_2030 : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo h_mem_hyp_2864 (h_step_hyp_6534 s a h ha0 h_mem_hyp_2864) (h_measurable_hyp_32 a h hba h_mem_hyp_2864 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans discrLogAbsDef_4)) le_rfl) (ha0.trans hμ.1).le
      have diff_on_diff_exists_lem_8 : Real.log (h / a) + Real.log (H / h) = Real.log P := by
        rw [← Real.log_mul (div_pos hh ha0).ne' (div_pos h_ne_zero_hyp_280 hh).ne']
        congr 1
        rw [h_step_hyp_7092]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [h_step_hyp_30842 s a h ha0 h_mem_hyp_2864] at core_arithmetic_le_lem_2030
      nlinarith [matrix_linear_eq_zero_lem_498, sum_eq_lem_2458, matrix_linear_le_of_norm_lem_6, matrix_linear_le_of_norm_lem_2, core_arithmetic_le_lem_2030, h3, diff_on_diff_exists_lem_8, hc, hnb, h_le_hyp_12176]
    · have matrix_linear_le_of_norm_lem_6 : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (h_integrable_le_hyp 0 a le_rfl ha0.le h_mem_hyp_4096)
          intervalIntegrable_const fun μ hμ => h_step_hyp_20748 μ hμ.1 (hμ.2.le.trans h_mem_hyp_4096)
      have core_arithmetic_le_lem_2030 : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo h_tendsto_hyp_68 (h_step_hyp_6534 s b h polynomial_rings_eq_lem_496 h_tendsto_hyp_68) (h_measurable_hyp_32 b h le_rfl h_tendsto_hyp_68 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans discrLogAbsDef_4)) le_rfl) (polynomial_rings_eq_lem_496.trans hμ.1).le
      rw [h_step_hyp_30842 s b h polynomial_rings_eq_lem_496 h_tendsto_hyp_68] at core_arithmetic_le_lem_2030
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have h_le_hyp_2520 : s ≤ n * a := by
        rw [hsB]; nlinarith [(h_le_hyp_9322 a ha0 h_mem_hyp_4096).2, matrix_eq_lem_224 a]
      have diff_on_diff_exists_lem_8 : Real.log (h / b) + Real.log (H / h) = Real.log P - Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hh polynomial_rings_eq_lem_496).ne' (div_pos h_ne_zero_hyp_280 hh).ne',
          ← Real.log_div hP0.ne' (div_pos polynomial_rings_eq_lem_496 ha0).ne']
        congr 1
        rw [h_step_hyp_7092, h_step_hyp_47810]
        field_simp
      have hlb : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab.le)
      have linear_recurrence_eq_lem_486 : s * Real.log (b / a) ≤ (n * a) * Real.log (b / a) := mul_le_mul_of_nonneg_right h_le_hyp_2520 hlb
      have linear_recurrence_eq_lem_500 : (n * a) * Real.log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos polynomial_rings_eq_lem_496 ha0)) (mul_nonneg core_arithmetic_le_lem_1142 ha0.le)
      have linear_recurrence_eq_lem_320 : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have polynomial_rings_eq_lem_5442 : s * Real.log (h / b) + s * Real.log (H / h) = s * Real.log P - s * Real.log (b / a) := by
        rw [← mul_add, diff_on_diff_exists_lem_8, mul_sub]
      nlinarith [matrix_linear_le_of_norm_lem_6, core_arithmetic_le_lem_2030, h3, hc, hnb, h_le_hyp_12176, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, polynomial_rings_eq_lem_5442]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg h_tendsto_hyp_68 fun μ hμ => by
        have h0 : 0 < μ := polynomial_rings_eq_lem_496.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (core_arithmetic_eq_zero_lem_46 μ)) hs0) h0.le
    have h_le_hyp_668 : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg discrLogAbsDef_4 fun μ hμ => by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have witt_subspace_eq_zero_lem_174 : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua h_step_hyp_58426
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (h_integrable_le_hyp 0 u le_rfl hu (hua.trans h_mem_hyp_4096))
              intervalIntegrable_const fun μ hμ => by
                have h0 : 0 < μ := hμ.1
                have := (h_le_hyp_9322 μ h0 (hμ.2.le.trans (hua.trans h_mem_hyp_4096))).2
                rw [h_lt_hyp_1162 μ (hμ.2.trans_le h_step_hyp_58426), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * Real.log (H / β) := by
      rcases le_or_gt a β with h_step_hyp_41164 | h_mem_hyp_2266
      · exact (witt_subspace_eq_zero_lem_174 a ha0.le le_rfl h_step_hyp_41164).trans h_le_hyp_12176
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (h_integrable_le_hyp 0 β le_rfl hβ.le (h_mem_hyp_2266.le.trans h_mem_hyp_4096)) (h_integrable_le_hyp β a hβ.le h_mem_hyp_2266.le h_mem_hyp_4096)
        have polynomial_rings_eq_lem_4406 : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo h_mem_hyp_2266.le (h_integrable_le_hyp β a hβ.le h_mem_hyp_2266.le h_mem_hyp_4096)
            (h_step_hyp_6534 ϑ β a hβ h_mem_hyp_2266.le) fun μ hμ => div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans h_step_hyp_30578) (hβ.trans hμ.1).le
        rw [h_step_hyp_30842 ϑ β a hβ h_mem_hyp_2266.le] at polynomial_rings_eq_lem_4406
        have diff_on_diff_exists_lem_8 : Real.log (a / β) ≤ Real.log (H / β) :=
          Real.log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right h_mem_hyp_4096 hβ.le)
        nlinarith [witt_subspace_eq_zero_lem_174 β hβ.le h_mem_hyp_2266.le le_rfl, split, polynomial_rings_eq_lem_4406, mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 val_fld_2606]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) core_arithmetic_le_lem_1142) hh.le) hP0.le
    rw [h_ne_zero_hyp_1822, zero_mul, sub_zero]
    rw [h_ne_zero_hyp_1822] at hR1 h_le_hyp_668
    linarith

end AnalyticZeroFree
