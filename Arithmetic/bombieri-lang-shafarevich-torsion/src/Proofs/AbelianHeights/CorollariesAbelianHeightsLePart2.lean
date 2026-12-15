module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

namespace Corollaries

open AbcStatement NumberField Real Module

private lemma abelian_heights_le_lem_1148 {x : ℝ} (hx : 0 ≤ x) : 0 < 1 / ((36 * x + 40) + 1) := by
  positivity

private lemma abelian_heights_le_lem_1070 {x : ℝ} (hx : 0 ≤ x) : 1 / ((36 * x + 40) + 1) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma abelian_heights_le_lem_172 {x M T L c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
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

private lemma abelian_heights_lt_lem_22 : log 1728 < 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have h_dvd_hyp_98 : exp 8 = exp 1 ^ 8 := by
    rw [← exp_nat_mul]
    norm_num
  rw [h_dvd_hyp_98]
  calc (1728 : ℝ) < 2.7 ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he.le 8

public theorem discr_finrank_abs_ne_zero_lem : IsCoreArithmeticEqPred170 := by
  intro h_le_hyp_8720 h_ne_zero_hyp_538 h_eq_hyp_3170 h_disjoint_hyp_10 C hC
  have key : ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        max (logMinDisc W) (ht (jInv W) - log 1728) ≤
          (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) +
            (7 * (C d (szpiroIndex m) : ℝ) + 56) := by
    intro d m F _ _ hF W hW
    have hx : (0 : ℝ) ≤ m := m.cast_nonneg
    have hidx : ((szpiroIndex m : ℕ) : ℝ) = 36 * (m : ℝ) + 40 := by
      simp [szpiroIndex]
    have h_eq_hyp_8250 := hC d (szpiroIndex m)
    rw [hidx] at h_eq_hyp_8250
    have hS := h_le_hyp_8720 d _ _ (abelian_heights_le_lem_1148 hx) (abelian_heights_le_lem_1070 hx) h_eq_hyp_8250 h_ne_zero_hyp_538 h_eq_hyp_3170 h_disjoint_hyp_10 F hF W hW
    exact abelian_heights_le_lem_172 hx (Nat.cast_nonneg _) hS
  constructor
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_left (logMinDisc W) (ht (jInv W) - log 1728)
    simp only [szpiroFieldSharpConst]
    push_cast
    linarith
  · intro d m F _ _ hF W hW
    have hb := key d m F hF W hW
    have hm := le_max_right (logMinDisc W) (ht (jInv W) - log 1728)
    have hl := abelian_heights_lt_lem_22
    simp only [szpiroFieldSharpConst]
    push_cast
    linarith

end Corollaries
