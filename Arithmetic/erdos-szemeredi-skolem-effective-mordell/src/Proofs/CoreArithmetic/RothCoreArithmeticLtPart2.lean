module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth

theorem core_arithmetic_lt_lem_732 : IsMatrixLinearLePred6 := by
  intro n r v hn hr hnr core_arithmetic_eq_lem_15176
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h_eq_hyp_8556 : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : abelian_heights_eq_lem_2828 r v = 1 := by rw [abelian_heights_eq_lem_2828, if_pos h]
    have he : core_arithmetic_eq_lem_4614 r v = v := by rw [core_arithmetic_eq_lem_4614, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, h_step_hyp_5224⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : abelian_heights_eq_lem_2828 r v = k := by rw [abelian_heights_eq_lem_2828, if_neg (not_le.mpr h), h_step_hyp_5224]
    have hdm : r * k + v % r = v := by rw [h_step_hyp_5224]; exact Nat.div_add_mod v r
    have absDef_164 : v % r < r := Nat.mod_lt v (by omega)
    have h_eq_hyp_2206 : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [h_step_hyp_5224]; exact (Nat.le_div_iff_mul_le (by omega)).2 h_eq_hyp_2206
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : core_arithmetic_eq_lem_4614 r v = r := by
      rw [core_arithmetic_eq_lem_4614, hk]
      have core_arithmetic_exists_lem_758 : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul core_arithmetic_exists_lem_758).2 hhi)
      · exact (Nat.le_div_iff_mul_le core_arithmetic_exists_lem_758).2 hlo
    have hrv : r ≤ v := by nlinarith
    have artin_galois_exists_of_submodule_matrix_lem : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, artin_galois_exists_of_submodule_matrix_lem, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast absDef_164
    have h_step_hyp_27728 : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h_step_hyp_56588 : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_56588 (by linarith : (0 : ℝ) ≤ n)]
    nlinarith

end Arithmetic2.Roth
