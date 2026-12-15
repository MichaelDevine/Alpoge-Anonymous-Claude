import Proofs.PolynomialRings.GenusAbelianHeightsNs314

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs1008.CoreArithmeticNs3860
open Arithmetic2.MilnorWood.Genus

theorem core_arithmetic_le_lem_3388 (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem core_arithmetic_le_lem_1964 (s : ℕ) : 8 * s ≤ ex s := by
  have h : 8 * s ≤ (s + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((s : ℤ) - 2)]
  exact le_trans h (core_arithmetic_le_lem_3388 s)

theorem core_arithmetic_le_lem_1502 (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := core_arithmetic_le_lem_3388 s
  nlinarith

theorem core_arithmetic_lt_lem_710 (s : ℕ) : s < ex s := by
  have := core_arithmetic_le_lem_1502 s
  omega

theorem core_arithmetic_le_lem_5350 (s : ℕ) : s ^ 2 ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (core_arithmetic_le_lem_3388 s)

theorem core_arithmetic_le_lem_4670 (s : ℕ) : 2 ^ s ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega))

theorem mono_abs_le_lem_14 (s : ℕ) : s.factorial ≤ ex s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [ex]
  · exact le_trans (Nat.factorial_le_pow s)
      (le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem mono_eq_lem_26 : Monotone ex := fun a b h =>
  le_trans (Nat.pow_le_pow_left (by omega) (a + 2)) (Nat.pow_le_pow_right (by omega) (by omega))

theorem mono_le_lem_70 (n : ℕ) : Monotone ex^[n] := mono_eq_lem_26.iterate n

theorem abs_le_lem_604 (n s : ℕ) : n + s ≤ ex^[n] s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (ex s)
    have := core_arithmetic_lt_lem_710 s
    omega

theorem core_arithmetic_le_lem_6758 {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact mono_le_lem_70 m (le_trans (Nat.le_add_left s k) (abs_le_lem_604 k s))

theorem core_arithmetic_le_lem_5834 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := core_arithmetic_le_lem_3388 g
    nlinarith
  calc (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ ex (ex g) := core_arithmetic_le_lem_5350 _
    _ = ex^[2] g := rfl

theorem core_arithmetic_le_lem_5440 (g : ℕ) : small g ≤ ex^[4] g := by
  have h2 := core_arithmetic_le_lem_5834 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = ((4 * g + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex^[2] g) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ ex (ex^[2] g) := core_arithmetic_le_lem_5350 _
      _ = ex^[3] g := (Function.iterate_succ_apply' ex 2 g).symm
  calc small g = ((4 * g + 2) ^ 4).factorial := rfl
    _ ≤ (ex^[3] g).factorial := Nat.factorial_le h4
    _ ≤ ex (ex^[3] g) := mono_abs_le_lem_14 _
    _ = ex^[4] g := (Function.iterate_succ_apply' ex 3 g).symm

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs1008.CoreArithmeticNs3860
