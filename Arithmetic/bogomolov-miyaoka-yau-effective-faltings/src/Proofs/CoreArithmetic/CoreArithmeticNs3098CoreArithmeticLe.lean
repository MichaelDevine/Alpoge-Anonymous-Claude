import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs3098

theorem core_arithmetic_le_lem_3438 (s : ℕ) : s + 2 ≤ ex s :=
  Nat.le_self_pow (by omega) (s + 2)

private theorem core_arithmetic_le_lem_5350 (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem core_arithmetic_le_lem_1502 (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := core_arithmetic_le_lem_5350 s
  nlinarith

private theorem core_arithmetic_le_lem_1052 (s : ℕ) : 4 * s + 4 ≤ ex s := by
  have := core_arithmetic_le_lem_5350 s
  nlinarith

theorem artin_galois_le_lem_988 : Monotone ex := by
  intro a b hab
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem core_arithmetic_eq_lem_20052 (g : ℕ) : StrictMono fun k => ex^[k] g := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := core_arithmetic_le_lem_3438 (ex^[k] g)
  omega

theorem mono_le_lem_126 (g : ℕ) : Monotone fun k => ex^[k] g :=
  (core_arithmetic_eq_lem_20052 g).monotone

theorem abs_le_lem_1806 (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : (4 * g + 2) ^ 8 + 2 ≤ ex^[k] g := by
  refine le_trans ?_ (mono_le_lem_126 g hk)
  show (4 * g + 2) ^ 8 + 2 ≤ ex (ex g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · decide
  set x := ex g with hx
  have h_eq_hyp_3496 : 27 ≤ x := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * g + 1 ≤ x := by
    have := core_arithmetic_le_lem_5350 g
    nlinarith
  have h1 : (4 * g + 3) ^ 9 ≤ (x + 2) ^ (x + 2) := by
    calc (4 * g + 3) ^ 9 ≤ (x + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (4 * g + 2) ^ 8 + 2 ≤ (4 * g + 3) ^ 9 := by
    have e1 : (4 * g + 2) ^ 8 ≤ (4 * g + 3) ^ 8 := Nat.pow_le_pow_left (by omega) _
    have e2 : (4 * g + 3) ^ 9 = (4 * g + 3) ^ 8 * (4 * g + 3) := pow_succ _ _
    have matrix_linear_eq_lem_9940 : 1 ≤ (4 * g + 3) ^ 8 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  exact h2.trans h1

theorem core_arithmetic_le_lem_4204 (g : ℕ) {k : ℕ} (hk : 2 ≤ k) : 2 * small g + 1 ≤ 2 ^ ex^[k] g := by
  set n := (4 * g + 2) ^ 4 with hn
  have hs : small g ≤ 2 ^ (n * n) := by
    calc small g = n.factorial := rfl
      _ ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have hnn : n * n + 2 ≤ ex^[k] g := by
    have := abs_le_lem_1806 g hk
    have e : n * n = (4 * g + 2) ^ 8 := by rw [hn, ← pow_add]
    omega
  have h1 : 1 ≤ 2 ^ (n * n) := Nat.one_le_two_pow
  calc 2 * small g + 1 ≤ 2 ^ (n * n + 2) := by rw [pow_add]; omega
    _ ≤ 2 ^ ex^[k] g := Nat.pow_le_pow_right (by omega) hnn

theorem core_arithmetic_le_lem_2582 {g k : ℕ} (hk : k ≤ 110 * g + 70) : ex^[k] g < IsPolynomialRingsEqPred900 g := by
  have h4 : 256 * g + 340 ≤ ex^[4] g := by
    have a1 := core_arithmetic_le_lem_1052 g
    have a2 := core_arithmetic_le_lem_1052 (ex g)
    have a3 := core_arithmetic_le_lem_1052 (ex (ex g))
    have polynomial_rings_le_lem_1128 := core_arithmetic_le_lem_1052 (ex (ex (ex g)))
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    omega
  have h_eq_hyp_32 : ex^[4] g ≤ ex^[9] g := mono_le_lem_126 g (by norm_num)
  exact core_arithmetic_eq_lem_20052 g (show k < ex^[9] g by omega)

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs3098
