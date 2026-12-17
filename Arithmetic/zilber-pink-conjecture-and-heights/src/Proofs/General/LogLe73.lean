module
public import Proofs.Measure.MeasurableMeasureIntegrable80

@[expose] public section

noncomputable section
namespace aux_sym_9833.aux_sym_7357

theorem aux_le_lem_1594 {t lam : ℝ} (ht : 0 < t) (aux_sym_3877 : t ≤ lam) (μ : ℝ) : aux_sym_5421 t lam μ ≤ 1 := by
  unfold aux_sym_5421
  have hl : 0 < lam := ht.trans_le aux_sym_3877
  rcases le_or_gt 0 μ with hμ | hμ
  · have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have hinv : 1 / lam ≤ 1 / t := one_div_le_one_div_of_le ht aux_sym_3877
    have hm : μ * (1 / t) ≤ μ * (1 / lam) := mul_le_mul_of_nonpos_left hinv hμ.le
    have e1 : μ / t = μ * (1 / t) := by ring
    have e2 : 2 * μ / lam = 2 * (μ * (1 / lam)) := by ring
    linarith

private theorem log_le_lem_817 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  exact h

private theorem aux_le_lem_2218 {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (aux_sym_5421 t lam μ') 0 - max (aux_sym_5421 t lam μ) 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  have aux_sym_2099 : min 1 (μ' / t) - min 1 (μ / t) ≤ Real.log μ' - Real.log μ := by
    rcases le_or_gt t μ with htμ | htμ
    · have h1 : min 1 (μ / t) = 1 := min_eq_left ((one_le_div ht).2 htμ)
      have h2 : min 1 (μ' / t) ≤ 1 := min_le_left _ _
      linarith
    · have hμt : min 1 (μ / t) = μ / t := min_eq_right ((div_le_one ht).2 htμ.le)
      set b := min t μ' with hb
      have aux_sym_989 : 0 < b := lt_min ht hμ'
      have hbt : b ≤ t := min_le_left _ _
      have h_step_6207 : b ≤ μ' := min_le_right _ _
      have h_step_34433 : μ ≤ b := le_min htμ.le hle
      have hbe : min 1 (μ' / t) = b / t := by
        rcases le_total t μ' with h | h
        · rw [min_eq_left ((one_le_div ht).2 h), hb, min_eq_left h, div_self ht.ne']
        · rw [min_eq_right ((div_le_one ht).2 h), hb, min_eq_right h]
      rw [hbe, hμt]
      have aux_sym_5336 : b / t - μ / t ≤ 1 - μ / b := by
        rw [← sub_div, one_sub_div aux_sym_989.ne']
        exact div_le_div_of_nonneg_left (sub_nonneg.2 h_step_34433) aux_sym_989 hbt
      have aux_sym_5555 := log_le_lem_817 hμ aux_sym_989
      have aux_sym_3657 : Real.log b ≤ Real.log μ' := Real.log_le_log aux_sym_989 h_step_6207
      linarith
  have hg : aux_sym_5421 t lam μ' - aux_sym_5421 t lam μ ≤ 2 * (min 1 (μ' / t) - min 1 (μ / t)) - 2 * (μ' - μ) / lam := by
    unfold aux_sym_5421; ring_nf; linarith
  have hm := max_sub_max_le_max (aux_sym_5421 t lam μ') 0 (aux_sym_5421 t lam μ) 0
  rw [sub_zero] at hm
  have hq : 0 ≤ 2 * (μ' - μ) / lam := div_nonneg (by linarith) hl.le
  have h1 : aux_sym_5421 t lam μ' - aux_sym_5421 t lam μ ≤ 2 * (Real.log μ' - Real.log μ) := by linarith
  exact hm.trans (max_le h1 (by linarith))

private theorem aux_le_lem_9517 {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (aux_sym_5421 t lam μ) 0 - max (aux_sym_5421 t lam μ') 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  rcases le_or_gt (aux_sym_5421 t lam μ) 0 with hg | hg
  · rw [max_eq_right hg]
    have : 0 ≤ max (aux_sym_5421 t lam μ') 0 := le_max_right _ _
    linarith
  rw [max_eq_left hg.le]
  have h_step_16576 : min 1 (μ / t) ≤ min 1 (μ' / t) := min_le_min_left _ (div_le_div_of_nonneg_right hle ht.le)
  have hdiff : aux_sym_5421 t lam μ - aux_sym_5421 t lam μ' ≤ 2 * (μ' - μ) / lam := by
    have e : 2 * (μ' - μ) / lam = 2 * μ' / lam - 2 * μ / lam := by ring
    unfold aux_sym_5421
    linarith
  have htop : aux_sym_5421 t lam μ ≤ 1 - 2 * μ / lam := by
    unfold aux_sym_5421
    have : min 1 (μ / t) ≤ 1 := min_le_left _ _
    linarith
  have h_step_54988 : aux_sym_5421 t lam μ' ≤ max (aux_sym_5421 t lam μ') 0 := le_max_left _ _
  have h_step_39694 : 0 ≤ max (aux_sym_5421 t lam μ') 0 := le_max_right _ _
  rcases le_or_gt μ' lam with h_step_19882 | h_step_19882
  · have aux_sym_5336 : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      exact div_le_div_of_nonneg_left (by linarith) hμ' h_step_19882
    have aux_sym_5555 := log_le_lem_817 hμ hμ'
    have e : 2 * (μ' - μ) / lam = 2 * ((μ' - μ) / lam) := by ring
    linarith
  · have aux_sym_5555 := log_le_lem_817 hμ hl
    have aux_sym_3657 : Real.log lam ≤ Real.log μ' := Real.log_le_log hl h_step_19882.le
    have e : 2 * μ / lam = 2 * (μ / lam) := by ring
    have hs : 0 ≤ μ / lam := div_nonneg hμ.le hl.le
    linarith

theorem log_le_lem_458 {t lam : ℝ} (ht : 0 < t) (aux_sym_3877 : t ≤ lam) {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (aux_sym_5421 t lam μ) 0 - max (aux_sym_5421 t lam μ') 0| ≤ 2 * |Real.log μ - Real.log μ'| := by
  have hl : 0 < lam := ht.trans_le aux_sym_3877
  wlog hle : μ ≤ μ' generalizing μ μ'
  · rw [abs_sub_comm, abs_sub_comm (Real.log μ)]
    exact this hμ' hμ (not_le.1 hle).le
  have hL : Real.log μ ≤ Real.log μ' := Real.log_le_log hμ hle
  rw [abs_sub_comm (Real.log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  constructor
  · have := aux_le_lem_2218 ht hl hμ hle
    linarith
  · exact aux_le_lem_9517 ht hl hμ hle

end aux_sym_9833.aux_sym_7357
