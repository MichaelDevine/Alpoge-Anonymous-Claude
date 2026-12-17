module
public import Mathlib

@[expose] public section

namespace aux_sym_9833

open MeasureTheory

theorem integral_log_le_of_measurable_lem {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (aux_sym_706 : ∀ μ, 0 ≤ f μ) (aux_sym_875 : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (h_step_28681 : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Set.Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Set.Ioi 0)) (h_step_27393 : ∀ μ ∈ Set.Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (h_step_50325 : β ≤ H) (hh : 0 < h) (aux_sym_4586 : h ≤ H) (hP : 2 ≤ P) (h_step_43303 : 4 * H / P ≤ h) (aux_sym_4395 : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * Real.log (H / β) ≤
      (∫ μ in Set.Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Set.Ioc h H, min μ s / μ) -
        s * Real.log P := by
  have hP0 : 0 < P := by linarith
  have h_step_8519 : 0 < H := lt_of_lt_of_le hh aux_sym_4586
  have aux_sym_1930 : 0 ≤ n := (aux_sym_706 0).trans (aux_sym_875 0)
  have h_step_43734 : 0 ≤ ϑ * Real.log (H / β) := mul_nonneg aux_sym_4395 (Real.log_nonneg ((one_le_div hβ).2 h_step_50325))
  set a := H / P with h_step_6211
  set b := 4 * h / P with h_step_42297
  have ha0 : 0 < a := div_pos h_step_8519 hP0
  have aux_sym_989 : 0 < b := div_pos (by linarith) hP0
  have h_step_45048 : 4 * a ≤ h := by
    have := h_step_43303
    rw [mul_div_assoc] at this
    exact this
  have h_step_37184 : a ≤ h := by linarith
  have h_step_52633 : a ≤ H := le_trans h_step_37184 aux_sym_4586
  have h_step_20804 : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 h_step_43303
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_4586 hP0.le]
  have h_step_29025 : b ≤ h := by
    rw [h_step_42297, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [h_step_42297]; ring
  have h_step_33236 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ ∧ de μ ≤ μ * f μ := fun μ h1 h2 => h_step_27393 μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 =>
    hde (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le h2)) h2
  have h_step_18359 : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(h_step_33236 μ h1 h2).2, aux_sym_875 μ]
  have aux_sym_7400 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 =>
    div_nonneg (h_step_33236 μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (h_step_33236 a ha0 h_step_52633).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ => de μ / μ) (Set.Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ => n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Set.Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (aux_sym_7400 μ hμ.1 hμ.2)]
      exact h_step_18359 μ hμ.1 hμ.2
  have h_step_41069 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ => de μ / μ) volume u v :=
    fun u v hu huv aux_sym_6589 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Set.Ioc_subset_Ioc hu aux_sym_6589))
  have hIm : IntegrableOn (fun μ => min (μ * f μ) s / μ) (Set.Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      have h0 : 0 < μ := aux_sym_989.trans hμ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (aux_sym_706 μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, aux_sym_875 μ]
  have h_step_11012 : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ => min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv aux_sym_6589 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Set.Ioc_subset_Ioc hu aux_sym_6589))
  have h_step_5708 : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ => c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have h_step_27226 : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * Real.log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ => c / μ) = fun μ => c * μ⁻¹ from funext fun μ => div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le h_step_29025,
    ← intervalIntegral.integral_of_le aux_sym_4586]
  rcases hs with hsB | ⟨h_step_48637, h_step_26984⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 => by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (h_step_33236 μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * Real.log (H / h) := by
      rw [← h_step_27226 s h H hh aux_sym_4586]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Set.uIoc_of_le aux_sym_4586] at hμ
      have h1 := hsμ μ (h_step_37184.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have aux_sym_3609 := intervalIntegral.integral_add_adjacent_intervals
        (h_step_41069 0 b le_rfl aux_sym_989.le (hba.trans h_step_52633)) (h_step_41069 b a aux_sym_989.le hba h_step_52633)
      have aux_sym_10292 := intervalIntegral.integral_add_adjacent_intervals
        (h_step_11012 b a le_rfl hba h_step_37184) (h_step_11012 a h hba h_step_37184 le_rfl)
      have aux_sym_6900 : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo aux_sym_989.le (h_step_41069 0 b le_rfl aux_sym_989.le (hba.trans h_step_52633))
          intervalIntegrable_const fun μ hμ => h_step_18359 μ hμ.1 (hμ.2.le.trans (hba.trans h_step_52633))
      have aux_sym_1226 : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (h_step_41069 b a aux_sym_989.le hba h_step_52633) (h_step_11012 b a le_rfl hba h_step_37184)
          fun μ hμ => by
            have h0 : 0 < μ := aux_sym_989.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (h_step_33236 μ h0 (hμ.2.le.trans h_step_52633)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have aux_sym_3396 : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo h_step_37184 (h_step_5708 s a h ha0 h_step_37184) (h_step_11012 a h hba h_step_37184 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans aux_sym_4586)) le_rfl) (ha0.trans hμ.1).le
      have aux_sym_5417 : Real.log (h / a) + Real.log (H / h) = Real.log P := by
        rw [← Real.log_mul (div_pos hh ha0).ne' (div_pos h_step_8519 hh).ne']
        congr 1
        rw [h_step_6211]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [h_step_27226 s a h ha0 h_step_37184] at aux_sym_3396
      nlinarith [aux_sym_3609, aux_sym_10292, aux_sym_6900, aux_sym_1226, aux_sym_3396, h3, aux_sym_5417, hc, hnb, h_step_43734]
    · have aux_sym_6900 : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (h_step_41069 0 a le_rfl ha0.le h_step_52633)
          intervalIntegrable_const fun μ hμ => h_step_18359 μ hμ.1 (hμ.2.le.trans h_step_52633)
      have aux_sym_3396 : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo h_step_29025 (h_step_5708 s b h aux_sym_989 h_step_29025) (h_step_11012 b h le_rfl h_step_29025 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans aux_sym_4586)) le_rfl) (aux_sym_989.trans hμ.1).le
      rw [h_step_27226 s b h aux_sym_989 h_step_29025] at aux_sym_3396
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have h_step_9191 : s ≤ n * a := by
        rw [hsB]; nlinarith [(h_step_33236 a ha0 h_step_52633).2, aux_sym_875 a]
      have aux_sym_5417 : Real.log (h / b) + Real.log (H / h) = Real.log P - Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hh aux_sym_989).ne' (div_pos h_step_8519 hh).ne',
          ← Real.log_div hP0.ne' (div_pos aux_sym_989 ha0).ne']
        congr 1
        rw [h_step_6211, h_step_42297]
        field_simp
      have hlb : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab.le)
      have aux_sym_5336 : s * Real.log (b / a) ≤ (n * a) * Real.log (b / a) := mul_le_mul_of_nonneg_right h_step_9191 hlb
      have aux_sym_5555 : (n * a) * Real.log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos aux_sym_989 ha0)) (mul_nonneg aux_sym_1930 ha0.le)
      have aux_sym_3657 : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have aux_sym_8119 : s * Real.log (h / b) + s * Real.log (H / h) = s * Real.log P - s * Real.log (b / a) := by
        rw [← mul_add, aux_sym_5417, mul_sub]
      nlinarith [aux_sym_6900, aux_sym_3396, h3, hc, hnb, h_step_43734, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_8119]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg h_step_29025 fun μ hμ => by
        have h0 : 0 < μ := aux_sym_989.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (aux_sym_706 μ)) hs0) h0.le
    have h_step_2433 : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg aux_sym_4586 fun μ hμ => by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have aux_sym_6647 : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua h_step_51711
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (h_step_41069 0 u le_rfl hu (hua.trans h_step_52633))
              intervalIntegrable_const fun μ hμ => by
                have h0 : 0 < μ := hμ.1
                have := (h_step_33236 μ h0 (hμ.2.le.trans (hua.trans h_step_52633))).2
                rw [h_step_28681 μ (hμ.2.trans_le h_step_51711), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * Real.log (H / β) := by
      rcases le_or_gt a β with h_step_36335 | h_step_29591
      · exact (aux_sym_6647 a ha0.le le_rfl h_step_36335).trans h_step_43734
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (h_step_41069 0 β le_rfl hβ.le (h_step_29591.le.trans h_step_52633)) (h_step_41069 β a hβ.le h_step_29591.le h_step_52633)
        have aux_sym_6691 : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo h_step_29591.le (h_step_41069 β a hβ.le h_step_29591.le h_step_52633)
            (h_step_5708 ϑ β a hβ h_step_29591.le) fun μ hμ => div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans h_step_26984) (hβ.trans hμ.1).le
        rw [h_step_27226 ϑ β a hβ h_step_29591.le] at aux_sym_6691
        have aux_sym_5417 : Real.log (a / β) ≤ Real.log (H / β) :=
          Real.log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right h_step_52633 hβ.le)
        nlinarith [aux_sym_6647 β hβ.le h_step_29591.le le_rfl, split, aux_sym_6691, mul_le_mul_of_nonneg_left aux_sym_5417 aux_sym_4395]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) aux_sym_1930) hh.le) hP0.le
    rw [h_step_48637, zero_mul, sub_zero]
    rw [h_step_48637] at hR1 h_step_2433
    linarith

end aux_sym_9833
