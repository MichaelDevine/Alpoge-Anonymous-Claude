module
public import Proofs.NumberField.NumberFieldComputableCard

namespace AuxNs3019

open aux_sym_4157 NumberField Real Module

private lemma aux_lt_lem_1307 {x : ℝ} (hx : 0 ≤ x) : 0 < 1 / ((36 * x + 40) + 1) := by
  positivity

private lemma aux_lt_lem_1202 {x : ℝ} (hx : 0 ≤ x) : 1 / ((36 * x + 40) + 1) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma aux_le_lem_1346 {x M T L c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : (1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M ≤
      (1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) :
    M ≤ (6 + 1 / (x + 1)) * (T + L) + (7 * c + 56) := by
  have hk : 0 < 36 * x + 40 + 1 := by positivity
  have hx1 : 0 < x + 1 := by positivity
  have hl : (36 * x + 40 + 1) * ((1 - 5 * (1 / ((36 * x + 40) + 1))) / 6 * M) =
      (6 * x + 6) * M := by
    field_simp
    ring
  have hr : (36 * x + 40 + 1) * ((1 + 1 / ((36 * x + 40) + 1)) * (T + 8 + L) + c) =
      (36 * x + 42) * (T + 8 + L) + (36 * x + 41) * c := by
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left h hk.le
  rw [hl, hr] at hm
  have he : (6 + 1 / (x + 1)) * (T + L) = 6 * (6 * x + 7) * (T + L) / (6 * x + 6) := by
    field_simp
    ring
  rw [he, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx hc]

private lemma log_lt_lem_6 : log 1728 < 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have h_step_21241 : exp 8 = exp 1 ^ 8 := by
    rw [← exp_nat_mul]
    norm_num
  rw [h_step_21241]
  calc (1728 : ℝ) < 2.7 ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he.le 8

public theorem aux_lem_25880 : auxDef_894 := by
  intro h_step_31185 h_step_15425 h_step_18094 h_step_8908 C hC
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * (logTameCond_2 W + log |(discr F : ℝ)| / d) +
            (7 * (C d (szpiroIndex_2 m) : ℝ) + 56) := by
    intro d m F _ _ hF W hW
    have hx : (0 : ℝ) ≤ m := m.cast_nonneg
    have hidx : ((szpiroIndex_2 m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp [szpiroIndex_2]
    have h_step_47271 := hC d (szpiroIndex_2 m)
    rw [hidx] at h_step_47271
    have hS := h_step_31185 d _ _ (aux_lt_lem_1307 hx) (aux_lt_lem_1202 hx) h_step_47271 h_step_15425 h_step_18094 h_step_8908 F hF W hW
    exact aux_le_lem_1346 hx (Nat.cast_nonneg _) hS
  constructor
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_left (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728)
    simp only [szpiroFieldSharpConst_2]
    push_cast
    linarith
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_right (logMinDisc_2 W) (ht (aux_sym_4971 W) - log 1728)
    have hl := log_lt_lem_6
    simp only [szpiroFieldSharpConst_2]
    push_cast
    linarith

end AuxNs3019
