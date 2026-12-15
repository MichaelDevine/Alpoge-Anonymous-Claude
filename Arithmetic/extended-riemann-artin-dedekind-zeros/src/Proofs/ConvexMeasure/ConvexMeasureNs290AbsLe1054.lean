module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLePred60
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.ConvexMeasureNs890.ConvexMeasureNs290

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs130

theorem abs_le_lem_1054 {g : CoreArithmeticNs2422} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.absDef_114 i) (h' : μ ∈ g.absDef_114 i') : i = i' := by
  simp only [AnalyticZeroFree.CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h h'
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  · have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.val_fld_6058.le)) g.val_fld_5168.le
    linarith [h.2, h'.1]
  · have hc : (i' : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i' + 1) * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.val_fld_6058.le)) g.val_fld_5168.le
    linarith [h.1, h'.2]

theorem convex_measure_lt_lem_324 {g : CoreArithmeticNs2422} (f : ℕ → ℕ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) (j : ℕ) :
    Full.IsSumLtPred18 g f j μ = if j < f i then 1 else 0 := by
  simp only [Full.IsSumLtPred18]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j < f i <;> simp [hj, hμ]
  · intro b _ hb
    have hb' : μ ∉ g.absDef_114 b := fun hb' => hb (abs_le_lem_1054 hb' hμ)
    simp [hb']
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem convex_measure_eq_zero_lem_758 {g : CoreArithmeticNs2422} (f : ℕ → ℕ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) (j : ℕ) :
    Full.IsSumLtPred18 g f j μ = 0 := by
  simp only [Full.IsSumLtPred18]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hμ i (Finset.mem_range.mp hi)
  simp [this]

theorem convex_measure_mem_of_log_lem {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) {m n : ℕ} (hmn : m ≤ n) (i₀ val_fld_1420 : ℕ)
    (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / η⌉₊) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) ∧
      (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).CoreArithmeticNs2604 (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) ∧
      (∀ j μ, (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) j μ ≤ 1) ∧
      ∀ j μ, (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) j μ ≠ 0 → (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β < μ ∧ μ < 3 * h := by
  have hfm : ∀ i, (fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) i ≤ m := by
    intro i
    simp only
    split_ifs <;> omega
  have hle : ∀ j μ, (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420) fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) j μ ≤ 1 := by
    intro j μ
    by_cases hμ : ∃ i < (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).K, μ ∈ (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      rw [convex_measure_lt_lem_324 _ hi h_step_hyp_31552]
      split_ifs <;> simp
    · push_neg at hμ
      rw [convex_measure_eq_zero_lem_758 _ hμ]
      exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i hi μ hμ μ' hμ' => ?_,
    fun j μ hμ => convex_measure_eq_zero_lem_758 _ hμ j⟩, hle, fun j μ coeff_ne_zero_of_val_lem => ?_⟩
  · show Measurable fun μ => ∑ i ∈ Finset.range (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).K, _
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < (fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) i
    · simp only [hc, if_true]
      exact measurable_const.indicator (by simp only [AnalyticZeroFree.CoreArithmeticNs2422.absDef_114]; exact measurableSet_Ioc)
    · simp only [hc, if_false]
      exact measurable_const
  · by_cases hμ : ∃ i < (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).K, μ ∈ (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      rw [convex_measure_lt_lem_324 _ hi h_step_hyp_31552, convex_measure_lt_lem_324 _ hi h_step_hyp_31552]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
    · push_neg at hμ
      rw [convex_measure_eq_zero_lem_758 _ hμ, convex_measure_eq_zero_lem_758 _ hμ]
  · funext μ
    simp only [Full.IsSumLtPred18, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < (fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) i := by
      have := hfm i
      omega
    simp [this]
  · rw [convex_measure_lt_lem_324 _ hi hμ, convex_measure_lt_lem_324 _ hi hμ']
  · by_cases hμ : ∃ i < (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).K, μ ∈ (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).absDef_114 i
    · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
      simp only [AnalyticZeroFree.CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h_step_hyp_31552
      have hβ := (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).val_fld_5168
      have h_lt_hyp_1032 : (0 : ℝ) ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      constructor
      · exact lt_of_le_of_lt (le_mul_of_one_le_right hβ.le (Real.one_le_exp h_lt_hyp_1032)) h_step_hyp_31552.1
      · have h_step_hyp_53404 : ((i : ℝ) + 1) ≤ ((i₀ + val_fld_1420 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        have h1 : (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β * Real.exp  ((i + 1) * η) ≤
            (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β * Real.exp (((i₀  + val_fld_1420 : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_hyp_53404 hη.le)) hβ.le
        have h2 : (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β * Real.exp  (((i₀ + val_fld_1420 : ℕ) : ℝ) * η) = h * Real.exp (val_fld_1420 * η) := by
          show h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (((i₀         + val_fld_1420 : ℕ) : ℝ) * η) = h * Real.exp (val_fld_1420 * η)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have h_log_le_hyp_934 : (val_fld_1420 : ℝ) < Real.log 2 / η + 1 := by
          rw [h_ne_hyp_194]
          exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg       (by norm_num)) hη.le)
        have h_log_le_hyp_1112 : (val_fld_1420 : ℝ) * η < Real.log 2 + η := by
          have := mul_lt_mul_of_pos_right h_log_le_hyp_934 hη
          rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at          this
        have h_log_le_hyp_226 : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)         < 3 / 2 by norm_num)
          norm_num at this ⊢
          linarith
        have h_log_le_hyp_354 : Real.log 3 = Real.log 2 + Real.log (3 / 2)      := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hlt : (val_fld_1420 : ℝ) * η < Real.log 3 := by linarith
        have h3 : Real.exp (val_fld_1420 * η) < 3 := by
          calc Real.exp (val_fld_1420 * η) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hlt
            _ = 3 := Real.exp_log (by norm_num)
        have h4 : h * Real.exp (val_fld_1420 * η) < 3 * h := by nlinarith
        have h5 : μ ≤ (coreArithmeticDef_1666 h η hh hη val_fld_128 i₀ val_fld_1420).β * Real.exp ((i + 1) * η) := h_step_hyp_31552.2
        linarith
    · push_neg at hμ
      exact absurd (convex_measure_eq_zero_lem_758 _ hμ j) coeff_ne_zero_of_val_lem

end ArtinDedekindLSeries.Base.ConvexMeasureNs890.ConvexMeasureNs290
