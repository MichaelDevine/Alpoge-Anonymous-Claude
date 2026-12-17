module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem aux_lt_lem_1094 (A B : ℤ) : 0 < aux_sym_9248 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem aux_lt_lem_90 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    0 < auxDef_7081 f A B := by
  have := aux_lt_lem_1094 A B
  unfold auxDef_7081
  positivity

private theorem aux_iff_lem_822 {d N X : ℝ} (hd : 0 < d) (hN : 0 < N) :
    d ≤ d / N * X ↔ N ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_le_mul_iff_right₀ hd]

private theorem aux_le_lem_10475 (hB : auxDef_8906) (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ)
    (A B : ℤ) : |auxDef_12064 f X n A B| ≤ 1 := by
  have hs : |(aux_sym_9229 n A B : ℝ)| ≤ 1 := by exact_mod_cast (hB f n A B).1
  have hi : |aux_sym_9688 (((|aux_sym_2112 A B| : ℤ) : ℝ) ≤ prodDef_65 f n A B * X)| ≤ 1 := by
    unfold aux_sym_9688; split_ifs <;> simp
  rw [auxDef_12064, abs_mul]
  simpa using mul_le_mul hs hi (abs_nonneg _) zero_le_one

theorem aux_lem_27899 : auxDef_6650 := by
  intro hId h_step_48638 h_step_14542 f X Y hY A B hD
  set M := 36 * (aux_sym_2112 A B).natAbs ^ 3
  set T := M.divisors.filter fun n => ¬ n ≤ ⌊Y⌋₊
  have hM : M ≠ 0 := by simp [M, hD]
  have hd : (0 : ℝ) < ((|aux_sym_2112 A B| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hD
  have hN : (0 : ℝ) < auxDef_7081 f A B := by exact_mod_cast aux_lt_lem_90 f A B
  have h_step_27684 : ∑ n ∈ M.divisors, auxDef_12064 f X n A B =
      aux_sym_9688 (aux_sym_1463 A B ∧ (auxDef_7081 f A B : ℝ) ≤ X) := by
    refine (hId f A B hD fun v => aux_sym_9688 (((|aux_sym_2112 A B| : ℤ) : ℝ) ≤ v * X)).trans ?_
    rw [aux_iff_lem_822 hd hN]
    by_cases hR : aux_sym_1463 A B <;> by_cases hX : (auxDef_7081 f A B : ℝ) ≤ X <;>
      simp [aux_sym_9688, hR, hX]
  have h_step_49925 : ∑ n ∈ M.divisors.filter (· ≤ ⌊Y⌋₊), auxDef_12064 f X n A B =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_12064 f X n A B := by
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · obtain ⟨hn, h_step_55190⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hn, h_step_55190⟩
    · obtain ⟨hn1, h_step_55190⟩ := Finset.mem_Icc.1 hn
      have hs : aux_sym_9229 n A B = 0 := by
        by_contra hs
        exact hn' (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨(h_step_48638 A B hD).1 n hn1 hs, hM⟩, h_step_55190⟩)
      simp [auxDef_12064, hs]
  rw [← h_step_27684, ← h_step_49925, ← Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊Y⌋₊),
    add_sub_cancel_left]
  by_cases htail : auxDef_12102 f X Y A B
  ·
    have h1 : aux_sym_9688 (auxDef_12102 f X Y A B) = 1 := by simp [aux_sym_9688, htail]
    rw [h1, one_mul,
      ← Finset.sum_filter_of_ne (p := fun n => aux_sym_9229 n A B ≠ 0) fun n _ h hs => h (by
        simp [auxDef_12064, hs])]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ => aux_le_lem_10475 h_step_14542 f X n A B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.filter fun n => aux_sym_9229 n A B ≠ 0).card ≤
        (M.divisors.filter fun n => aux_sym_9229 n A B ≠ 0).card :=
      Finset.card_le_card fun n hn => by
        simp only [T, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    exact_mod_cast hcard.trans (h_step_48638 A B hD).2
  ·
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · simp [aux_sym_9688, htail]
    obtain ⟨-, h_step_55190⟩ := Finset.mem_filter.1 hn
    have h_step_29079 : Y < n := (Nat.floor_lt (by linarith)).1 (not_le.1 h_step_55190)
    by_cases hs : aux_sym_9229 n A B = 0
    · simp [auxDef_12064, hs]
    · have hle : ¬ ((|aux_sym_2112 A B| : ℤ) : ℝ) ≤ prodDef_65 f n A B * X := fun h =>
        htail ⟨hD, n, h_step_29079, hs, h⟩
      simp only [auxDef_12064, aux_sym_9688, hle, ↓reduceIte, mul_zero]

end AuxNs3019.AuxNs531
