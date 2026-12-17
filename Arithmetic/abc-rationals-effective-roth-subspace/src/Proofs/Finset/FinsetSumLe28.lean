import Proofs.MvPolynomial.MvpolySubmoduleAlgHom14

section

noncomputable section
namespace aux_sym_4781.aux_sym_319

theorem aux_le_lem_2747 (k s j : ℕ) : 0 ≤ auxDef_10795 k s j := by
  unfold auxDef_10795 auxDef_12514 auxDef_13324
  split_ifs <;> positivity

private theorem aux_eq_lem_16059 {k s j : ℕ} (hj : j ≠ 0) :
    auxDef_10795 k s j = 1 / (4 * auxDef_12514 k) * (auxDef_13324 k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [auxDef_10795, hj, ↓reduceIte]

theorem aux_le_lem_2829 (k : ℕ) : 0 ≤ auxDef_13324 k := by
  unfold auxDef_13324; positivity

theorem aux_lt_lem_118 {k : ℕ} (hk : 1 ≤ k) : 0 < auxDef_13324 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold auxDef_13324; positivity

section AuxNs6835
variable {ι κ φ : Type} {n s k : ℕ}

theorem aux_le_lem_10424 (hn : 0 < n) (l : AuxNs6835 ι κ φ s) : aux_sym_7386 ι κ φ n s l ≤ n := by
  unfold aux_sym_7386; split <;> omega

end AuxNs6835

section AuxNs5867
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem aux_lt_lem_459 : 0 < auxDef_12514 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold auxDef_12514; positivity

theorem aux_le_lem_10184 :
    0 < auxDef_13324 k / (k : ℝ) ^ 2 ∧ auxDef_13324 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold auxDef_13324
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem aux_lt_lem_187 (j : ℕ) : 0 < auxDef_10795 k s (j + 1) := by
  have := aux_lt_lem_459 hk
  have := (aux_le_lem_10184 hk).1
  rw [aux_eq_lem_16059 j.succ_ne_zero]
  positivity

theorem aux_le_lem_4778 {j : ℕ} (hj : j < s) : 12 * auxDef_10795 k s j ≤ auxDef_10795 k s (j + 1) := by
  rcases j with _ | j
  · simpa [auxDef_10795] using (aux_lt_lem_187 (s := s) hk 0).le
  have e : auxDef_10795 k s (j + 1) =
      auxDef_10795 k s (j + 1 + 1) * (auxDef_13324 k / (k : ℝ) ^ 2) := by
    rw [aux_eq_lem_16059 j.succ_ne_zero, aux_eq_lem_16059 (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (aux_le_lem_10184 hk).2
    (aux_lt_lem_187 (s := s) hk (j + 1)).le
  linarith

theorem finset_sum_le_lem_20 {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, auxDef_10795 k s (i + 1) ≤ 2 * auxDef_10795 k s j := by
  induction j with
  | zero => simp [auxDef_10795]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), aux_le_lem_4778 hk (show j < s by omega), aux_le_lem_2747 k s j]

theorem aux_le_lem_7398 (j : ℕ) : auxDef_12514 k * auxDef_10795 k s j ≤ 1 / 4 := by
  have hq := aux_lt_lem_459 hk
  obtain ⟨h0, h12⟩ := aux_le_lem_10184 hk
  rw [auxDef_10795]
  split_ifs
  · norm_num
  · have h1 : (auxDef_13324 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : auxDef_12514 k / (4 * auxDef_12514 k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem aux_eq_lem_451 : auxDef_348 k s = auxDef_10795 k s 1 * (auxDef_13324 k / (k : ℝ) ^ 2) / 20 := by
  rw [auxDef_348]; ring

theorem aux_lt_lem_1153 : 0 < auxDef_348 k s := by
  have := aux_lt_lem_187 (s := s) hk 0
  have := (aux_le_lem_10184 hk).1
  rw [aux_eq_lem_451 hk]; positivity

theorem aux_le_lem_2389 {j : ℕ} (hj : j < s) :
    240 * auxDef_348 k s ≤ auxDef_10795 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (aux_le_lem_10184 hk).2
      (aux_lt_lem_187 (s := s) hk 0).le
    rw [aux_eq_lem_451 hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), aux_le_lem_4778 hk hj, aux_lt_lem_187 (s := s) hk j]

omit hk in
theorem aux_eq_lem_7018 {j : ℕ} (hj : j < s) :
    finsetSumDef_42 k s j = finsetSumDef_42 k s (j + 1) + auxDef_12514 k * auxDef_10795 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [finsetSumDef_42, finsetSumDef_42, e, Finset.sum_insert (by simp)]
  ring

theorem aux_le_lem_947 {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : finsetSumDef_42 k s j ≤ finsetSumDef_42 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := aux_eq_lem_7018 (k := k) (show j < s by omega)
    have := mul_pos (aux_lt_lem_459 hk) (aux_lt_lem_187 (s := s) hk j)
    linarith [ih (by omega)]

theorem aux_le_lem_1586 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : finsetSumDef_42 k s j ≤ 2 / 3 := by
  refine (aux_le_lem_947 hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, auxDef_10795 k s i =
      ∑ i ∈ Finset.range s, auxDef_10795 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (auxDef_10795 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (finset_sum_le_lem_20 (s := s) hk le_rfl) (aux_lt_lem_459 hk).le
  have h5 : 1 ≤ auxDef_12514 k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold auxDef_12514; nlinarith
  have aux_sym_10106 := le_mul_of_one_le_left (aux_lt_lem_187 (s := s) hk 0).le h5
  rw [finsetSumDef_42, e]
  linarith [aux_le_lem_7398 (s := s) hk s, aux_le_lem_7398 (s := s) hk 1,
    aux_le_lem_2389 hk hs]

theorem aux_le_lem_3481 {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    auxDef_13431 k s j + 2 * auxDef_348 k s ≤ auxDef_13431 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (aux_lt_lem_1153 (s := s) hk).le
  unfold auxDef_13431
  linarith

end AuxNs5867

end aux_sym_4781.aux_sym_319
