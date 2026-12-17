import Proofs.Computability.PrimeComputable

namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249

theorem aux_lem_18294 : auxDef_10238 := by
  intro k F m C γ l₀ hk hm h_step_53365 aux_sym_9176 hC h_step_29846 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h_step_19372 : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt h_step_19372
  have h_step_37780 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at h_step_53365
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_step_37780
  have hl : 0 < l₀ := by
    by_contra hl; push_neg at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have h_step_2971 : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg h_step_19372.le 3]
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

theorem aux_lem_30490 : auxDef_401 := by
  intro k F m A aux_sym_1581 hk hm hA hs hFs
  have h_step_37780 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_step_37780
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * aux_sym_1581 by linarith)]

theorem aux_lem_21420 : auxDef_10332 := by
  intro k F m p aux_sym_1581 σ hk hm hFs hs hσ hp
  have h_step_37780 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast h_step_37780
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < aux_sym_1581 := by
    by_contra h; push_neg at h; nlinarith
  have h_step_19436 : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have h_step_31842 : aux_sym_1581 * (2 * k * F) ≤ aux_sym_1581 * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have aux_sym_6640 : (k:ℝ) ≤ aux_sym_1581 * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : aux_sym_1581 * σ ≤ σ := by nlinarith
  refine ⟨aux_sym_6640, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith

end aux_sym_5167.E.AuxNs3967
