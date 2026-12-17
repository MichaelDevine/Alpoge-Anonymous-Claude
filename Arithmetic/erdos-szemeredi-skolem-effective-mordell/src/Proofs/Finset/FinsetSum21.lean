import Proofs.Finset.ExpFinsetCoeff
import Proofs.Computability.ExpComputable
import Proofs.General.AuxLemmas998

namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_5167.E

def skolemExplicitInternal (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ aux_sym_4157.aux_sym_8097 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

namespace AuxNs2861

theorem finset_sum_le_lem_43 {f : ℕ → ℕ} {m c : ℕ} (h : ∀ i ≤ m, f i ≤ c) :
    ∑ i ∈ Finset.range (m + 1), f i ≤ (m + 1) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) f c fun i hi =>
    h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

theorem aux_le_lem_9889 {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 0 < b) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

theorem aux_lt_lem_716 (N : ℕ) : 0 < N ^ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact pow_pos h N

theorem aux_le_lem_337 {N' N : ℕ} (h : N' ≤ N) : N' ^ N' ≤ N ^ N := by
  rcases N'.eq_zero_or_pos with rfl | h'
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (aux_lt_lem_716 N)
  · exact aux_le_lem_9889 h h (h'.trans_le h)

theorem aux_le_lem_1024 {n e d n' e' d' : ℕ} (hn : n ≤ n') (he : e ≤ e') (hd : d ≤ d') :
    auxDef_6289 n e d ≤ auxDef_6289 n' e' d' := by
  unfold auxDef_6289
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (AuxNs6786.aux_lem_28060 4 (by omega)))

theorem aux_le_lem_9462 {N' N : ℕ} (h : N' ≤ N) : skolemPeriod_2 N' ≤ skolemPeriod_2 N := by
  unfold skolemPeriod_2 auxDef_661
  exact Nat.factorial_le (aux_le_lem_9889 (Nat.mul_le_mul_left 2 (Nat.factorial_le h))
    (Nat.add_le_add_right (Nat.factorial_le h) 1) (Nat.mul_pos two_pos (Nat.factorial_pos N)))

theorem aux_le_lem_2756 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    auxDef_9006 N' M ≤ auxDef_9006 N M := by
  unfold auxDef_9006
  exact Nat.mul_le_mul (Nat.factorial_le h) (aux_le_lem_9889
    (Nat.mul_le_mul (aux_le_lem_337 h) (Nat.pow_le_pow_right (Nat.succ_pos M) h)) h
    (Nat.mul_pos (aux_lt_lem_716 N) (pow_pos (Nat.succ_pos M) N)))

theorem aux_le_lem_9012 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    auxDef_490 N' M ≤ auxDef_490 N M := by
  unfold auxDef_490 auxDef_1790
  have hL := aux_le_lem_9462 h
  have h_step_14704 : 0 < 2 * skolemPeriod_2 N := Nat.mul_pos two_pos (Nat.factorial_pos _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
    (Nat.pow_le_pow_right (Nat.succ_pos M) hL))
    (aux_le_lem_9889 (Nat.mul_le_mul_left 2 hL) h h_step_14704)) (aux_le_lem_2756 M h)

theorem aux_le_lem_9355 {N' N : ℕ} (h : N' ≤ N) :
    finsetSumDef_102 auxDef_6289 N' ≤ (N + 1) * ((N.factorial + 1) * auxDef_6289 N N N.factorial) := by
  unfold finsetSumDef_102
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), auxDef_6289 n N' d
      ≤ (N' + 1) * ((N'.factorial + 1) * auxDef_6289 N N N.factorial) :=
        finset_sum_le_lem_43 fun n hn => finset_sum_le_lem_43 fun d hd =>
          aux_le_lem_1024 (hn.trans h) h (hd.trans hF)
    _ ≤ (N + 1) * ((N.factorial + 1) * auxDef_6289 N N N.factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem aux_le_lem_394 {N' N : ℕ} (h : N' ≤ N) :
    finsetSumDef_154 auxDef_9329 N' ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) := by
  unfold finsetSumDef_154
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), auxDef_9329 n d
      ≤ (N' + 1) * ((N'.factorial + 1) * (2 * N.factorial ^ 3)) :=
        finset_sum_le_lem_43 fun n _ => finset_sum_le_lem_43 fun d hd =>
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans hF) 3)
    _ ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem aux_le_lem_10263 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    auxDef_11828 auxDef_6289 auxDef_9329 N' M ≤
      (N + 1) * ((N.factorial + 1) * auxDef_6289 N N N.factorial) *
        (1 + skolemPeriod_2 N * (M + 1) + N * auxDef_490 N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        auxDef_490 N M + 1 := by
  unfold auxDef_11828
  have h1 := aux_le_lem_9355 h
  have h2 := aux_le_lem_394 h
  have h3 := aux_le_lem_9462 h
  have h4 := aux_le_lem_9012 M h
  gcongr

theorem aux_le_lem_4620 (N M : ℕ) :
    auxDef_10030 auxDef_6289 auxDef_9329 N M ≤ skolemExplicitInternal N M := by
  have hs : finsetSumDef_49 auxDef_6289 auxDef_9329 N M ≤
      (N + 1) * (skolemPeriod_2 N * ((N + 1) * ((N.factorial + 1) * auxDef_6289 N N N.factorial) *
        (1 + skolemPeriod_2 N * (M + 1) + N * auxDef_490 N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        auxDef_490 N M + 1 + 1)) + N := by
    unfold finsetSumDef_49
    exact Nat.add_le_add_right (finset_sum_le_lem_43 fun N' hN' =>
      Nat.mul_le_mul (aux_le_lem_9462 hN') (Nat.add_le_add_right (aux_le_lem_10263 M hN') 1)) N
  unfold auxDef_10030
  exact Nat.add_le_add_right hs _

end AuxNs2861

theorem skolemBound_explicit_internal : SkolemBoundInternal skolemExplicitInternal := fun N M c u0 hc hu hz => by
  obtain ⟨k, hk, h⟩ := aux_lem_4832 auxDef_6289 auxDef_9329 aux_lem_15960 aux_lem_19024
    N M c u0 hc hu hz
  exact ⟨k, hk.trans (AuxNs2861.aux_le_lem_4620 N M), h⟩

end aux_sym_5167.AuxNs191.AuxNs380
