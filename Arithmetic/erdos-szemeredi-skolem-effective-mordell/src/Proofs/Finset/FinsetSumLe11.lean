module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

namespace aux_sym_5167.AuxNs191

private theorem aux_le_lem_2371 {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    finsetSumDef_6 n s ≤ (4 * s * (1 - s)) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1s : 0 ≤ 1 - s := by linarith
  have hss : s ≤ 1 - s := by linarith
  have h_step_12338 : ∀ i ∈ Finset.range (m + 1),
      (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * s ^ (m + 1 + i) * (1 - s) ^ (m + 1 - 1 - i) ≤
        (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * (s ^ (m + 1) * (1 - s) ^ m) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have aux_sym_5406 : s ^ (m + 1 + i) * (1 - s) ^ (m + 1 - 1 - i) ≤ s ^ (m + 1) * (1 - s) ^ m := by
      have hsplit : (1 - s) ^ m = (1 - s) ^ i * (1 - s) ^ (m + 1 - 1 - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [pow_add, hsplit]
      have hsi : s ^ i ≤ (1 - s) ^ i := pow_le_pow_left₀ hs0 hss i
      have hA : 0 ≤ s ^ (m + 1) := pow_nonneg hs0 _
      have hB : 0 ≤ (1 - s) ^ (m + 1 - 1 - i) := pow_nonneg h1s _
      calc s ^ (m + 1) * s ^ i * (1 - s) ^ (m + 1 - 1 - i)
          = s ^ (m + 1) * (s ^ i * (1 - s) ^ (m + 1 - 1 - i)) := by ring
        _ ≤ s ^ (m + 1) * ((1 - s) ^ i * (1 - s) ^ (m + 1 - 1 - i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsi hB) hA
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left aux_sym_5406 (Nat.cast_nonneg _)
  have h_step_38854 : (∑ i ∈ Finset.range (m + 1), (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ)) ≤
      2 ^ (2 * m + 1) := by
    have aux_sym_1276 : ∑ i ∈ Finset.range (m + 1), (2 * (m + 1) - 1).choose (m + 1 + i) ≤ 2 ^ (2 * m + 1) := by
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2]
      have h_step_27684 := Nat.sum_range_choose (2 * m + 1)
      have hr : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by ring
      rw [hr, Finset.sum_range_add] at h_step_27684
      omega
    exact_mod_cast aux_sym_1276
  have hP : 0 ≤ s ^ (m + 1) * (1 - s) ^ m := mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h1s _)
  calc finsetSumDef_6 (m + 1) s
      ≤ ∑ i ∈ Finset.range (m + 1),
          (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * (s ^ (m + 1) * (1 - s) ^ m) := by
        unfold finsetSumDef_6
        exact Finset.sum_le_sum h_step_12338
    _ = (∑ i ∈ Finset.range (m + 1), (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ)) *
          (s ^ (m + 1) * (1 - s) ^ m) := by rw [Finset.sum_mul]
    _ ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) := mul_le_mul_of_nonneg_right h_step_38854 hP
    _ ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) * (2 * (1 - s)) := by
        have h2 : 1 ≤ 2 * (1 - s) := by linarith
        have h0 : 0 ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) := mul_nonneg (by positivity) hP
        nlinarith
    _ = (4 * s * (1 - s)) ^ (m + 1) := by
        have h4 : (4 : ℝ) ^ (m + 1) = 2 ^ (2 * m + 1) * 2 := by
          rw [pow_succ (2 : ℝ) (2 * m), pow_mul, pow_succ]
          norm_num
          ring
        rw [mul_pow, mul_pow, h4]
        ring

theorem aux_lem_10351 {n d : ℕ} {κ : ℝ} (h : auxDef_6390 n d κ) : auxDef_6605 n d κ := by
  obtain ⟨h_step_38926, hd⟩ := h
  refine ⟨h_step_38926, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [finsetSumDef_6]
  have h_step_18868 : 0 < κ := by linarith
  have hs0 : 0 ≤ 1 / κ := by positivity
  have aux_sym_4074 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h_step_38926
  have hI := aux_le_lem_2371 hn hs0 aux_sym_4074
  have hq : (4 * (1 / κ) * (1 - 1 / κ)) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [pow_mul, ← div_pow]
    congr 1
    field_simp
  have hY : 0 < κ ^ (2 * n) := by positivity
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) * finsetSumDef_6 n (1 / κ) ≤ d * ((4 * (κ - 1)) ^ n / κ ^ (2 * n)) := by
        rw [← hq]
        exact mul_le_mul_of_nonneg_left hI aux_sym_6653
    _ = d * (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by rw [mul_div_assoc]
    _ ≤ 1 := by rw [div_le_one hY]; exact hd

theorem aux_lem_12127 : auxDef_11228 := by
  intro n d κ h
  rcases h with h | h
  · exact Or.inl (aux_lem_10351 h)
  · exact Or.inr h

end aux_sym_5167.AuxNs191
