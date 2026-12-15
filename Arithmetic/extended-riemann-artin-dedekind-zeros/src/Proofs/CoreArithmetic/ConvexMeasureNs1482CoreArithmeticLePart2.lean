module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482WittSubspace534

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1482

theorem core_arithmetic_le_lem_1098 {t lam : ℝ} (ht : 0 < t) (core_arithmetic_prop_lem_1342 : t ≤ lam) (μ : ℝ) : wittSubspaceDef_534 t lam μ ≤ 1 := by
  unfold wittSubspaceDef_534
  have hl : 0 < lam := ht.trans_le core_arithmetic_prop_lem_1342
  rcases le_or_gt 0 μ with hμ | hμ
  · have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have hinv : 1 / lam ≤ 1 / t := one_div_le_one_div_of_le ht core_arithmetic_prop_lem_1342
    have hm : μ * (1 / t) ≤ μ * (1 / lam) := mul_le_mul_of_nonpos_left hinv hμ.le
    have e1 : μ / t = μ * (1 / t) := by ring
    have e2 : 2 * μ / lam = 2 * (μ * (1 / lam)) := by ring
    linarith

private theorem log_le_lem_1528 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  exact h

private theorem card_le_lem_264 {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (wittSubspaceDef_534 t lam μ') 0 - max (wittSubspaceDef_534 t lam μ) 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  have artin_galois_exists_of_submodule_matrix_lem : min 1 (μ' / t) - min 1 (μ / t) ≤ Real.log μ' - Real.log μ := by
    rcases le_or_gt t μ with htμ | htμ
    · have h1 : min 1 (μ / t) = 1 := min_eq_left ((one_le_div ht).2 htμ)
      have h2 : min 1 (μ' / t) ≤ 1 := min_le_left _ _
      linarith
    · have hμt : min 1 (μ / t) = μ / t := min_eq_right ((div_le_one ht).2 htμ.le)
      set b := min t μ' with hb
      have polynomial_rings_eq_lem_496 : 0 < b := lt_min ht hμ'
      have hbt : b ≤ t := min_le_left _ _
      have h_le_hyp_1652 : b ≤ μ' := min_le_right _ _
      have h_step_hyp_38966 : μ ≤ b := le_min htμ.le hle
      have hbe : min 1 (μ' / t) = b / t := by
        rcases le_total t μ' with h | h
        · rw [min_eq_left ((one_le_div ht).2 h), hb, min_eq_left h, div_self ht.ne']
        · rw [min_eq_right ((div_le_one ht).2 h), hb, min_eq_right h]
      rw [hbe, hμt]
      have linear_recurrence_eq_lem_486 : b / t - μ / t ≤ 1 - μ / b := by
        rw [← sub_div, one_sub_div polynomial_rings_eq_lem_496.ne']
        exact div_le_div_of_nonneg_left (sub_nonneg.2 h_step_hyp_38966) polynomial_rings_eq_lem_496 hbt
      have linear_recurrence_eq_lem_500 := log_le_lem_1528 hμ polynomial_rings_eq_lem_496
      have linear_recurrence_eq_lem_320 : Real.log b ≤ Real.log μ' := Real.log_le_log polynomial_rings_eq_lem_496 h_le_hyp_1652
      linarith
  have hg : wittSubspaceDef_534 t lam μ' - wittSubspaceDef_534 t lam μ ≤ 2 * (min 1 (μ' / t) - min 1 (μ / t)) - 2 * (μ' - μ) / lam := by
    unfold wittSubspaceDef_534; ring_nf; linarith
  have hm := max_sub_max_le_max (wittSubspaceDef_534 t lam μ') 0 (wittSubspaceDef_534 t lam μ) 0
  rw [sub_zero] at hm
  have hq : 0 ≤ 2 * (μ' - μ) / lam := div_nonneg (by linarith) hl.le
  have h1 : wittSubspaceDef_534 t lam μ' - wittSubspaceDef_534 t lam μ ≤ 2 * (Real.log μ' - Real.log μ) := by linarith
  exact hm.trans (max_le h1 (by linarith))

private theorem sum_le_lem_1382 {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (wittSubspaceDef_534 t lam μ) 0 - max (wittSubspaceDef_534 t lam μ') 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  rcases le_or_gt (wittSubspaceDef_534 t lam μ) 0 with hg | hg
  · rw [max_eq_right hg]
    have : 0 ≤ max (wittSubspaceDef_534 t lam μ') 0 := le_max_right _ _
    linarith
  rw [max_eq_left hg.le]
  have h_step_hyp_18768 : min 1 (μ / t) ≤ min 1 (μ' / t) := min_le_min_left _ (div_le_div_of_nonneg_right hle ht.le)
  have hdiff : wittSubspaceDef_534 t lam μ - wittSubspaceDef_534 t lam μ' ≤ 2 * (μ' - μ) / lam := by
    have e : 2 * (μ' - μ) / lam = 2 * μ' / lam - 2 * μ / lam := by ring
    unfold wittSubspaceDef_534
    linarith
  have htop : wittSubspaceDef_534 t lam μ ≤ 1 - 2 * μ / lam := by
    unfold wittSubspaceDef_534
    have : min 1 (μ / t) ≤ 1 := min_le_left _ _
    linarith
  have h_step_hyp_62116 : wittSubspaceDef_534 t lam μ' ≤ max (wittSubspaceDef_534 t lam μ') 0 := le_max_left _ _
  have h_lt_hyp_1640 : 0 ≤ max (wittSubspaceDef_534 t lam μ') 0 := le_max_right _ _
  rcases le_or_gt μ' lam with h_step_hyp_22498 | h_step_hyp_22498
  · have linear_recurrence_eq_lem_486 : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      exact div_le_div_of_nonneg_left (by linarith) hμ' h_step_hyp_22498
    have linear_recurrence_eq_lem_500 := log_le_lem_1528 hμ hμ'
    have e : 2 * (μ' - μ) / lam = 2 * ((μ' - μ) / lam) := by ring
    linarith
  · have linear_recurrence_eq_lem_500 := log_le_lem_1528 hμ hl
    have linear_recurrence_eq_lem_320 : Real.log lam ≤ Real.log μ' := Real.log_le_log hl h_step_hyp_22498.le
    have e : 2 * μ / lam = 2 * (μ / lam) := by ring
    have hs : 0 ≤ μ / lam := div_nonneg hμ.le hl.le
    linarith

theorem log_abs_le_lem_116 {t lam : ℝ} (ht : 0 < t) (core_arithmetic_prop_lem_1342 : t ≤ lam) {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (wittSubspaceDef_534 t lam μ) 0 - max (wittSubspaceDef_534 t lam μ') 0| ≤ 2 * |Real.log μ - Real.log μ'| := by
  have hl : 0 < lam := ht.trans_le core_arithmetic_prop_lem_1342
  wlog hle : μ ≤ μ' generalizing μ μ'
  · rw [abs_sub_comm, abs_sub_comm (Real.log μ)]
    exact this hμ' hμ (not_le.1 hle).le
  have hL : Real.log μ ≤ Real.log μ' := Real.log_le_log hμ hle
  rw [abs_sub_comm (Real.log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  constructor
  · have := card_le_lem_264 ht hl hμ hle
    linarith
  · exact sum_le_lem_1382 ht hl hμ hle

end AnalyticZeroFree.ConvexMeasureNs1482
