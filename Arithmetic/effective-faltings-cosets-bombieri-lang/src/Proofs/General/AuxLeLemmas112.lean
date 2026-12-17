module
public import Proofs.Computability.ComputableFinsetCard

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs3327

theorem aux_le_lem_1592 (a b k n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) (hn : n ≤ 2 * k) :
    2 * a * b ^ n ≤ (2 * a * b ^ 2) ^ k := by
  rw [mul_pow, ← pow_mul]
  apply Nat.mul_le_mul
  · calc 2 * a = (2 * a) ^ 1 := (pow_one _).symm
      _ ≤ (2 * a) ^ k := Nat.pow_le_pow_right (by omega) hk
  · exact Nat.pow_le_pow_right hb (by omega)

end AuxNs3327

open AuxNs3327 in
theorem aux_lem_27951 : AuxNs3327 := by
  intro A B n hA hB hn
  set h := n / 2 with hh
  have aux_sym_4104 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
  have hc : 1 ≤ A * B ^ 2 := Nat.mul_le_mul hA aux_sym_4104
  have hn' : 4 * (A * B ^ 2) ≤ n := by rw [← mul_assoc]; exact hn
  clear hn
  have h_step_45801 : 1 ≤ A * B ^ n := Nat.mul_le_mul hA (Nat.one_le_pow _ _ hB)
  have h_step_23650 : 2 * A * B ^ 2 ≤ h + 1 := by
    have e2 : 2 * A * B ^ 2 = 2 * (A * B ^ 2) := by ring
    rw [e2]
    omega
  have hk : 1 ≤ n - h := by omega
  have aux_sym_969 : n ≤ 2 * (n - h) := by omega
  have hsum : h + (n - h) = n := by omega
  have hfac : h.factorial * (h + 1) ^ (n - h) ≤ n.factorial := by
    have key : h.factorial * (h + 1) ^ (n - h) ≤ (h + (n - h)).factorial :=
      Nat.factorial_mul_pow_le_factorial
    rwa [hsum] at key
  have aux_sym_5406 : (2 * A * B ^ 2) ^ (n - h) ≤ (h + 1) ^ (n - h) := Nat.pow_le_pow_left h_step_23650 _
  have h_step_7688 := aux_le_lem_1592 A B (n - h) n hA hB hk aux_sym_969
  have hf1 : (h + 1) ^ (n - h) ≤ h.factorial * (h + 1) ^ (n - h) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
  have : 2 * A * B ^ n = 2 * (A * B ^ n) := by ring
  omega

end aux_sym_5167.AuxNs3164.AuxNs3439
