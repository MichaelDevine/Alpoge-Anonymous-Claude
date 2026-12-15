module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem core_arithmetic_eq_lem_21826 (d : ℤ) (A B : ℤ) :
    wittSubspaceDef_222 (d ^ 4 * A) (d ^ 6 * B) = d ^ 12 * wittSubspaceDef_222 A B := by
  unfold wittSubspaceDef_222; ring

private theorem combinatorics_graph_le_lem_990 {p : ℕ} {A B : ℤ} (h : IsWittSubspaceLtPred6 p A B ≠ 0) :
    5 ≤ p ∧ (p : ℤ) ∣ wittSubspaceDef_222 A B := by
  unfold IsWittSubspaceLtPred6 at h
  split_ifs at h with h₁ h₂ <;> first | exact absurd rfl h | exact ⟨not_lt.mp h₁, h₂⟩

private theorem combinatorics_graph_ne_zero_lem_240 {p : ℕ} {A B : ℤ} (hp : 5 ≤ p)
    (hd : (p : ℤ) ∣ wittSubspaceDef_222 A B) : IsWittSubspaceLtPred6 p A B ≠ 0 := by
  unfold IsWittSubspaceLtPred6
  split_ifs <;> omega

private theorem log_card_le_lem_60 (hI : IsPrimeIffPred20) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : wittSubspaceDef_222 A' B' ≠ 0) :
    (IsProdLePred24 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')).primeFactors.card ≤
      (d * IsProdLePred24 A' B').primeFactors.card := by
  have h_eq_hyp_3386 : wittSubspaceDef_222 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [core_arithmetic_eq_lem_21826]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega))) hD
  have hN : IsProdLePred24 A' B' ≠ 0 := by
    intro h
    have := (hI A' B' hD).1
    rw [h, zero_mul] at this
    exact hD (Int.natAbs_eq_zero.mp this.symm)
  apply Finset.card_le_card
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : IsWittSubspaceLtPred6 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [← ((hI _ _ h_eq_hyp_3386).2 p hpp).2.2.1]
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨h5, hdvd⟩ := combinatorics_graph_le_lem_990 hfac
  rw [core_arithmetic_eq_lem_21826] at hdvd
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, mul_ne_zero (by omega) hN⟩
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h | h
  · exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow h)) _
  · refine dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos ?_) _
    rw [((hI A' B' hD).2 p hpp).2.2.1]
    exact combinatorics_graph_ne_zero_lem_240 h5 h

theorem combinatorics_graph_eq_lem_4828 : IsCoreArithmeticEqPred1742 := by
  intro hS hT hI f X Y hX hY A B ⟨hD, n, h_step_hyp_32994, h_step_hyp_63322, hle⟩
  obtain ⟨d, A', B', hd, rfl, rfl, h_step_hyp_26672⟩ := hS A B hD
  have hD' : wittSubspaceDef_222 A' B' ≠ 0 := by
    rw [core_arithmetic_eq_lem_21826] at hD; exact right_ne_zero_of_mul hD
  have hn : 1 ≤ n := by exact_mod_cast (hY.trans_lt h_step_hyp_32994).le
  obtain ⟨hdvd, nat_deg_eq_of_mvpoly_poly_lem_12⟩ := hT f d A' B' hd h_step_hyp_26672 hD' n hn h_step_hyp_63322
  obtain ⟨h_le_hyp_5224, -⟩ := hI A' B' hD'
  set N := IsProdLePred24 A' B'
  set J := wittSubspaceDef_476 A' B'
  have matrix_eq_zero_lem_168 : 0 < J := Nat.pos_of_ne_zero fun h => hD' <| Int.natAbs_eq_zero.mp <| by
    rw [← h_le_hyp_5224, h, mul_zero]
  have habs : ((|wittSubspaceDef_222 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')| : ℤ) : ℝ) =
      (d : ℝ) ^ 12 * N * J := by
    rw [core_arithmetic_eq_lem_21826, abs_mul, abs_pow, Nat.abs_cast, ← Int.natCast_natAbs, ← h_le_hyp_5224]
    push_cast; ring
  refine ⟨d, A', B', hd, rfl, rfl, h_step_hyp_26672, hD', ?_, ?_, log_card_le_lem_60 hI hd hD'⟩
  · have hJX : (d : ℝ) ^ 12 * N * J ≤ X * J := by
      rw [← habs, mul_comm X]
      exact hle.trans (mul_le_mul_of_nonneg_right nat_deg_eq_of_mvpoly_poly_lem_12 (by linarith))
    exact le_of_mul_le_mul_right hJX (by exact_mod_cast matrix_eq_zero_lem_168)
  · have := Nat.le_of_dvd (by positivity) hdvd
    calc Y < n := h_step_hyp_32994
      _ ≤ 36 * (d : ℝ) * (J : ℝ) ^ 3 := by exact_mod_cast this

end Corollaries.ConductorCount
