import Proofs.MvPolynomial.MvpolyLaurentMatrix3

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs1840.AuxNs6630
open aux_sym_5167.aux_sym_7962.AuxNs3968

theorem aux_le_lem_5213 (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_2933 (s : ℕ) : 8 * s ≤ ex s := by
  have h : 8 * s ≤ (s + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((s : ℤ) - 2)]
  exact le_trans h (aux_le_lem_5213 s)

theorem aux_le_lem_2192 (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := aux_le_lem_5213 s
  nlinarith

theorem aux_lt_lem_1042 (s : ℕ) : s < ex s := by
  have := aux_le_lem_2192 s
  omega

theorem aux_le_lem_8331 (s : ℕ) : s ^ 2 ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (aux_le_lem_5213 s)

theorem aux_le_lem_7233 (s : ℕ) : 2 ^ s ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega))

theorem aux_le_lem_5558 (s : ℕ) : s.factorial ≤ ex s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [ex]
  · exact le_trans (Nat.factorial_le_pow s)
      (le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem aux_mono_lem_27 : Monotone ex := fun a b h =>
  le_trans (Nat.pow_le_pow_left (by omega) (a + 2)) (Nat.pow_le_pow_right (by omega) (by omega))

theorem aux_mono_lem_83 (n : ℕ) : Monotone ex^[n] := aux_mono_lem_27.iterate n

theorem aux_le_lem_2740 (n s : ℕ) : n + s ≤ ex^[n] s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (ex s)
    have := aux_lt_lem_1042 s
    omega

theorem aux_le_lem_10574 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact aux_mono_lem_83 m (le_trans (Nat.le_add_left s k) (aux_le_lem_2740 k s))

theorem aux_le_lem_9198 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := aux_le_lem_5213 g
    nlinarith
  calc (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ ex (ex g) := aux_le_lem_8331 _
    _ = ex^[2] g := rfl

theorem aux_le_lem_8528 (g : ℕ) : small g ≤ ex^[4] g := by
  have h2 := aux_le_lem_9198 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = ((4 * g + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex^[2] g) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ ex (ex^[2] g) := aux_le_lem_8331 _
      _ = ex^[3] g := (Function.iterate_succ_apply' ex 2 g).symm
  calc small g = ((4 * g + 2) ^ 4).factorial := rfl
    _ ≤ (ex^[3] g).factorial := Nat.factorial_le h4
    _ ≤ ex (ex^[3] g) := aux_le_lem_5558 _
    _ = ex^[4] g := (Function.iterate_succ_apply' ex 3 g).symm

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.AuxNs1840.AuxNs6630
