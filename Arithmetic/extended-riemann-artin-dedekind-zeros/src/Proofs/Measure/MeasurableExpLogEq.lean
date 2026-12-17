module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Finset.LogNnrealFinset7
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasurableMeasureIntegrable95


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs2827.MeasurableExpNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs259

theorem aux_eq_lem_7318 {g : aux_sym_6503} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.aux_sym_2084 i) (h' : μ ∈ g.aux_sym_2084 i') : i = i' := by
  simp only [aux_sym_9833.aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h h'
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.fld_2681.le)) g.fld_2271.le
    linarith [h.2, h'.1]
  · have hc : (i' : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i' + 1) * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.fld_2681.le)) g.fld_2271.le
    linarith [h.1, h'.2]

theorem aux_lt_lem_1069 {g : aux_sym_6503} (f : ℕ → ℕ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) (j : ℕ) :
    aux_sym_142.nnrealFinsetIndicatorDef_6 g f j μ = if j < f i then 1 else 0 := by
  simp only [aux_sym_142.nnrealFinsetIndicatorDef_6]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j < f i <;> simp [hj, hμ]
  · intro b _ hb
    have hb' : μ ∉ g.aux_sym_2084 b := fun hb' => hb (aux_eq_lem_7318 hb' hμ)
    simp [hb']
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem aux_eq_zero_lem_1405 {g : aux_sym_6503} (f : ℕ → ℕ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) (j : ℕ) :
    aux_sym_142.nnrealFinsetIndicatorDef_6 g f j μ = 0 := by
  simp only [aux_sym_142.nnrealFinsetIndicatorDef_6]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hμ i (Finset.mem_range.mp hi)
  simp [this]

theorem ne_zero_of_log_lem_2 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) {m n : ℕ} (hmn : m ≤ n) (i₀ aux_sym_2565 : ℕ)
    (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) :
    aux_sym_9833.AuxNs5949 n (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) ∧
      (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).AuxNs4445 (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) ∧
      (∀ j μ, (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) j μ ≤ 1) ∧
      ∀ j μ, (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) j μ ≠ 0 → (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β < μ ∧ μ < 3 * h := by
  have hfm : ∀ i, (fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) i ≤ m := by
    intro i
    simp only
    split_ifs <;> omega
  have hle : ∀ j μ, (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) j μ ≤ 1 := by
    intro j μ
    by_cases hμ : ∃ i < (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).K, μ ∈ (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      rw [aux_lt_lem_1069 _ hi h_step_27829]
      split_ifs <;> simp
    · push_neg at hμ
      rw [aux_eq_zero_lem_1405 _ hμ]
      exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i hi μ hμ μ' hμ' => ?_,
    fun j μ hμ => aux_eq_zero_lem_1405 _ hμ j⟩, hle, fun j μ aux_sym_8036 => ?_⟩
  · show Measurable fun μ => ∑ i ∈ Finset.range (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).K, _
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < (fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) i
    · simp only [hc, if_true]
      exact measurable_const.indicator (by simp only [aux_sym_9833.aux_sym_6503.aux_sym_2084]; exact measurableSet_Ioc)
    · simp only [hc, if_false]
      exact measurable_const
  · by_cases hμ : ∃ i < (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).K, μ ∈ (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      rw [aux_lt_lem_1069 _ hi h_step_27829, aux_lt_lem_1069 _ hi h_step_27829]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
    · push_neg at hμ
      rw [aux_eq_zero_lem_1405 _ hμ, aux_eq_zero_lem_1405 _ hμ]
  · funext μ
    simp only [aux_sym_142.nnrealFinsetIndicatorDef_6, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < (fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) i := by
      have := hfm i
      omega
    simp [this]
  · rw [aux_lt_lem_1069 _ hi hμ, aux_lt_lem_1069 _ hi hμ']
  · by_cases hμ : ∃ i < (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).K, μ ∈ (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      simp only [aux_sym_9833.aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h_step_27829
      have hβ := (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).fld_2271
      have h_step_25833 : (0 : ℝ) ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      constructor
      · exact lt_of_le_of_lt (le_mul_of_one_le_right hβ.le (Real.one_le_exp h_step_25833)) h_step_27829.1
      · have h_step_47289 : ((i : ℝ) + 1) ≤ ((i₀ + aux_sym_2565 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        have h1 : (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β * Real.exp  ((i + 1) * η) ≤
            (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β * Real.exp (((i₀  + aux_sym_2565 : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_47289 hη.le)) hβ.le
        have h2 : (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β * Real.exp  (((i₀ + aux_sym_2565 : ℕ) : ℝ) * η) = h * Real.exp (aux_sym_2565 * η) := by
          show h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (((i₀         + aux_sym_2565 : ℕ) : ℝ) * η) = h * Real.exp (aux_sym_2565 * η)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have h_step_43956 : (aux_sym_2565 : ℝ) < Real.log 2 / η + 1 := by
          rw [h_step_22961]
          exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg       (by norm_num)) hη.le)
        have h_step_51205 : (aux_sym_2565 : ℝ) * η < Real.log 2 + η := by
          have := mul_lt_mul_of_pos_right h_step_43956 hη
          rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at          this
        have h_step_11540 : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)         < 3 / 2 by norm_num)
          norm_num at this ⊢
          linarith
        have h_step_17757 : Real.log 3 = Real.log 2 + Real.log (3 / 2)      := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hlt : (aux_sym_2565 : ℝ) * η < Real.log 3 := by linarith
        have h3 : Real.exp (aux_sym_2565 * η) < 3 := by
          calc Real.exp (aux_sym_2565 * η) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hlt
            _ = 3 := Real.exp_log (by norm_num)
        have h4 : h * Real.exp (aux_sym_2565 * η) < 3 * h := by nlinarith
        have h5 : μ ≤ (expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β * Real.exp ((i + 1) * η) := h_step_27829.2
        linarith
    · push_neg at hμ
      exact absurd (aux_eq_zero_lem_1405 _ hμ j) aux_sym_8036

end aux_sym_10207.Base.AuxNs2827.MeasurableExpNs
