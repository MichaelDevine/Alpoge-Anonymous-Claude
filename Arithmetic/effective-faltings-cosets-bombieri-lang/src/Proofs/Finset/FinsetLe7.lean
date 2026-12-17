module
public import Proofs.General.Log13

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157

namespace AuxNs5453

theorem aux_le_lem_8673 {m : ℕ} (hm : m ≠ 0) : aux_sym_9553 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem aux_le_lem_8357 {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : aux_sym_9553 m ≤ aux_sym_9553 n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

theorem aux_eq_lem_4463 (m : ℕ) {k : ℕ} (hk : k ≠ 0) : aux_sym_9553 (m ^ k) = aux_sym_9553 m := by
  unfold aux_sym_9553
  rw [Nat.primeFactors_pow m hk]

theorem aux_le_lem_7851 {n a b c d : ℕ} (hn : 0 < n) (ha : n = a ^ 2 * b ^ 3)
    (hc : n + 1 = c ^ 2 * d ^ 3) : aux_sym_9553 (n * 1 * (n + 1)) ≤ a * b * c * d := by
  have aux_sym_8036 : a * b * c * d ≠ 0 := by
    have h1 : a ^ 2 * b ^ 3 ≠ 0 := by omega
    have h2 : c ^ 2 * d ^ 3 ≠ 0 := by omega
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at h1 h2 ⊢
    exact ⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩
  have hdvd : n * 1 * (n + 1) ∣ (a * b * c * d) ^ 3 := by
    rw [mul_one, hc, ha]
    exact ⟨a * c, by ring⟩
  calc aux_sym_9553 (n * 1 * (n + 1)) ≤ aux_sym_9553 ((a * b * c * d) ^ 3) :=
        aux_le_lem_8357 hdvd (pow_ne_zero 3 aux_sym_8036)
    _ = aux_sym_9553 (a * b * c * d) := aux_eq_lem_4463 _ (by norm_num)
    _ ≤ a * b * c * d := aux_le_lem_8673 aux_sym_8036

end AuxNs5453

open AuxNs5453 in
theorem aux_lem_3553 : AuxNs5453 := by
  intro ε K hε hK n a b c d hn ha hc
  have habc := hK n 1 (n + 1) hn one_pos (Nat.coprime_one_right n) rfl
  have h_step_3470 := aux_le_lem_7851 hn ha hc
  have h_step_41765 : (a * b * c * d) ^ 2 * (b * d) ≤ (n + 1) ^ 2 := by
    have : (a * b * c * d) ^ 2 * (b * d) = n * (n + 1) := by rw [ha] at hc ⊢; rw [hc]; ring
    rw [this, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with h_step_50861
  set B : ℝ := ((b * d : ℕ) : ℝ) with h_step_18648
  set P : ℝ := ((a * b * c * d : ℕ) : ℝ) with h_step_45036
  set R : ℝ := ((aux_sym_9553 (n * 1 * (n + 1)) : ℕ) : ℝ) with h_step_40938
  have hN : 0 < N := by positivity
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := by positivity
  have hR : 0 ≤ R := by positivity
  have aux_sym_3785 : 0 ≤ 1 + ε := by linarith
  have ht : 0 ≤ (1 + ε) / 2 := by linarith
  have h_step_8783 : N ≤ K * R ^ (1 + ε) := by simpa [h_step_50861, h_step_40938] using habc
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have : K * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg hR _)
    linarith
  have h_step_33053 : R ^ (1 + ε) ≤ P ^ (1 + ε) :=
    Real.rpow_le_rpow hR (by simp only [h_step_40938, h_step_45036]; exact_mod_cast h_step_3470) aux_sym_3785
  have aux_sym_8200 : P ^ 2 * B ≤ N ^ 2 := by
    simp only [h_step_45036, h_step_18648, h_step_50861]; exact_mod_cast h_step_41765
  have aux_sym_5406 : (P ^ 2 * B) ^ ((1 + ε) / 2) ≤ (N ^ 2) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow (by positivity) aux_sym_8200 ht
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 + ε) / 2) = x ^ (1 + ε) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) hB, hsq P hP, hsq N hN.le,
    Real.rpow_add hN, Real.rpow_one] at aux_sym_5406
  have key : N * B ^ ((1 + ε) / 2) ≤ N * (K * N ^ ε) := by
    calc N * B ^ ((1 + ε) / 2) ≤ K * R ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right h_step_8783 (Real.rpow_nonneg hB _)
      _ ≤ K * P ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_33053 hK0)
            (Real.rpow_nonneg hB _)
      _ = K * (P ^ (1 + ε) * B ^ ((1 + ε) / 2)) := by ring
      _ ≤ K * (N * N ^ ε) := mul_le_mul_of_nonneg_left aux_sym_5406 hK0
      _ = N * (K * N ^ ε) := by ring
  exact le_of_mul_le_mul_left key hN

end aux_sym_5167.AuxNs3164
