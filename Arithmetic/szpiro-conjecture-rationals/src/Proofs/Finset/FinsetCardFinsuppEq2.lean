module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem aux_eq_lem_14058 (d : ℤ) (A B : ℤ) :
    aux_sym_2112 (d ^ 4 * A) (d ^ 6 * B) = d ^ 12 * aux_sym_2112 A B := by
  unfold aux_sym_2112; ring

private theorem aux_le_lem_3490 {p : ℕ} {A B : ℤ} (h : auxDef_1166 p A B ≠ 0) :
    5 ≤ p ∧ (p : ℤ) ∣ aux_sym_2112 A B := by
  unfold auxDef_1166 at h
  split_ifs at h with h₁ h₂ <;> first | exact absurd rfl h | exact ⟨not_lt.mp h₁, h₂⟩

private theorem aux_ne_zero_lem_523 {p : ℕ} {A B : ℤ} (hp : 5 ≤ p)
    (hd : (p : ℤ) ∣ aux_sym_2112 A B) : auxDef_1166 p A B ≠ 0 := by
  unfold auxDef_1166
  split_ifs <;> omega

private theorem card_le_lem_128 (hI : primeDef_159) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : aux_sym_2112 A' B' ≠ 0) :
    (aux_sym_9248 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')).primeFactors.card ≤
      (d * aux_sym_9248 A' B').primeFactors.card := by
  have h_step_19176 : aux_sym_2112 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [aux_eq_lem_14058]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega))) hD
  have hN : aux_sym_9248 A' B' ≠ 0 := by
    intro h
    have := (hI A' B' hD).1
    rw [h, zero_mul] at this
    exact hD (Int.natAbs_eq_zero.mp this.symm)
  apply Finset.card_le_card
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : auxDef_1166 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [← ((hI _ _ h_step_19176).2 p hpp).2.2.1]
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨h5, hdvd⟩ := aux_le_lem_3490 hfac
  rw [aux_eq_lem_14058] at hdvd
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, mul_ne_zero (by omega) hN⟩
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h | h
  · exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow h)) _
  · refine dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos ?_) _
    rw [((hI A' B' hD).2 p hpp).2.2.1]
    exact aux_ne_zero_lem_523 h5 h

theorem aux_lem_25688 : auxDef_8079 := by
  intro hS hT hI f X Y hX hY A B ⟨hD, n, h_step_29079, h_step_56076, hle⟩
  obtain ⟨d, A', B', hd, rfl, rfl, h_step_23599⟩ := hS A B hD
  have hD' : aux_sym_2112 A' B' ≠ 0 := by
    rw [aux_eq_lem_14058] at hD; exact right_ne_zero_of_mul hD
  have hn : 1 ≤ n := by exact_mod_cast (hY.trans_lt h_step_29079).le
  obtain ⟨hdvd, aux_sym_3318⟩ := hT f d A' B' hd h_step_23599 hD' n hn h_step_56076
  obtain ⟨h_step_18732, -⟩ := hI A' B' hD'
  set N := aux_sym_9248 A' B'
  set J := auxDef_5920 A' B'
  have aux_sym_5952 : 0 < J := Nat.pos_of_ne_zero fun h => hD' <| Int.natAbs_eq_zero.mp <| by
    rw [← h_step_18732, h, mul_zero]
  have habs : ((|aux_sym_2112 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')| : ℤ) : ℝ) =
      (d : ℝ) ^ 12 * N * J := by
    rw [aux_eq_lem_14058, abs_mul, abs_pow, Nat.abs_cast, ← Int.natCast_natAbs, ← h_step_18732]
    push_cast; ring
  refine ⟨d, A', B', hd, rfl, rfl, h_step_23599, hD', ?_, ?_, card_le_lem_128 hI hd hD'⟩
  · have hJX : (d : ℝ) ^ 12 * N * J ≤ X * J := by
      rw [← habs, mul_comm X]
      exact hle.trans (mul_le_mul_of_nonneg_right aux_sym_3318 (by linarith))
    exact le_of_mul_le_mul_right hJX (by exact_mod_cast aux_sym_5952)
  · have := Nat.le_of_dvd (by positivity) hdvd
    calc Y < n := h_step_29079
      _ ≤ 36 * (d : ℝ) * (J : ℝ) ^ 3 := by exact_mod_cast this

end AuxNs3019.AuxNs531
