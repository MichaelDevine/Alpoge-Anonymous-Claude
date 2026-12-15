import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart5

namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville

theorem core_arithmetic_le_lem_3812 : IsAbsLePred150 := by
  intro k F m C γ l₀ hk hm h_finite_hyp_214 val_fld_5594 hC h_le_hyp_8336 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h_eq_hyp_3408 : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt h_eq_hyp_3408
  have h_lt_hyp_1550 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at h_finite_hyp_214
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_lt_hyp_1550
  have hl : 0 < l₀ := by
    by_contra hl; push_neg at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have h_mvpoly_poly_eq_hyp_2 : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg h_eq_hyp_3408.le 3]
  have h1 : (|C - γ| + 2 * C) * (1 / (20 * (k:ℝ) ^ 4)) ≤ 1 / (2 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (show (0:ℝ) ≤ 2 * k by linarith)]
  have h2 : 1 / (2 * (k:ℝ) * F) / l₀ ≤ 1 / (2 * k) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith
  have h3 : 1 / (2 * (k:ℝ)) + 1 / (2 * k) = 1 / k := by
    rw [← add_div]; rw [div_eq_div_iff (by linarith) hK0]; ring
  linarith

theorem core_arithmetic_lt_lem_844 : IsCoreArithmeticLePred8 := by
  intro k F m A convexMeasureDef_132 hk hm hA hs hFs
  have h_lt_hyp_1550 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_lt_hyp_1550
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * convexMeasureDef_132 by linarith)]

theorem core_arithmetic_lt_lem_570 : IsCoreArithmeticLePred372 := by
  intro k F m p convexMeasureDef_132 σ hk hm hFs hs hσ hp
  have h_lt_hyp_1550 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_lt_hyp_1550
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < convexMeasureDef_132 := by
    by_contra h; push_neg at h; nlinarith
  have h_le_hyp_5402 : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have h_step_hyp_36098 : convexMeasureDef_132 * (2 * k * F) ≤ convexMeasureDef_132 * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have schemes_curves_mem_lem_272 : (k:ℝ) ≤ convexMeasureDef_132 * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : convexMeasureDef_132 * σ ≤ σ := by nlinarith
  refine ⟨schemes_curves_mem_lem_272, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith

end Arithmetic2.E.CoreArithmeticNs2322
