module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

namespace aux_sym_5167.AuxNs191

theorem aux_lem_26974 : auxDef_1131 := by
  intro n r v hn hr hnr aux_sym_6589
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h_step_48919 : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : aux_decl_945 r v = 1 := by rw [aux_decl_945, if_pos h]
    have he : aux_decl_552 r v = v := by rw [aux_decl_552, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, h_step_4589⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : aux_decl_945 r v = k := by rw [aux_decl_945, if_neg (not_le.mpr h), h_step_4589]
    have hdm : r * k + v % r = v := by rw [h_step_4589]; exact Nat.div_add_mod v r
    have aux_sym_3024 : v % r < r := Nat.mod_lt v (by omega)
    have h_step_12771 : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [h_step_4589]; exact (Nat.le_div_iff_mul_le (by omega)).2 h_step_12771
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : aux_decl_552 r v = r := by
      rw [aux_decl_552, hk]
      have aux_sym_6142 : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul aux_sym_6142).2 hhi)
      · exact (Nat.le_div_iff_mul_le aux_sym_6142).2 hlo
    have hrv : r ≤ v := by nlinarith
    have aux_sym_2099 : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, aux_sym_2099, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast aux_sym_3024
    have h_step_24512 : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h_step_50089 : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left h_step_50089 (by linarith : (0 : ℝ) ≤ n)]
    nlinarith

end aux_sym_5167.AuxNs191
