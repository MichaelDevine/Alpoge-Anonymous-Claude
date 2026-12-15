import Proofs.CoreArithmetic.WittSubspaceNs1058Part2

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2

private lemma core_arithmetic_le_lem_3380 {j : ℕ} (hj : 2 ≤ j) :
    6 ≤ coreArithmeticDef_376 j ∧ coreArithmeticDef_376 j + 2 ≤ 4 * j ∧ j ≤ coreArithmeticDef_376 j := by
  unfold coreArithmeticDef_376; omega

private lemma core_arithmetic_le_lem_814 (L : ℕ) : 2 * L + 5 ≤ 2 ^ (L + 3) := by
  have h := Nat.lt_two_pow_self (n := L)
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; omega

private lemma core_arithmetic_le_lem_66 (L : ℕ) :
    2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2) ≤ 2 ^
        (3 * L + 16) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hU : 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ (2 * L + 8) := by
    have : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    calc 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ 6 * (2 ^ (L + 1)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (2 * L + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hA : 20 * (2 * L + 5) + 77 ≤ 2 ^ (L + 8) := by
    have := core_arithmetic_le_lem_814 L
    rw [pow_add] at this ⊢; omega
  calc 2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2)
      = 40 * (2 ^ L + 1) ^ 2 * (20 * (2 * L + 5) + 77) := by ring
    _ ≤ 2 ^ (2 * L + 8) * 2 ^ (L + 8) := Nat.mul_le_mul hU hA
    _ = 2 ^ (3 * L + 16) := by rw [← pow_add]; ring_nf

private lemma core_arithmetic_le_lem_4716 (L N : ℕ) (hN : N ≤ 2 ^ (3 * L + 16)) :
    PolynomialRingsNs1992.polynomialRingsDef_1092 2 (2 ^ L) N ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := by
  unfold PolynomialRingsNs1992.polynomialRingsDef_1092
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 3) = 8 * 2 ^ L := by ring
  have matrix_linear_eq_lem_9940 : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have ha : 2 * (2 ^ L + 1) + 2 ≤ 2 ^ (L + 3) := by omega
  have hf : (2 * 2 ^ L).factorial ≤ 2 ^ ((L + 1) * (2 * 2 ^ L)) := by
    calc (2 * 2 ^ L).factorial ≤ (2 * 2 ^ L) ^ (2 * 2 ^ L) := Nat.factorial_le_pow _
      _ = 2 ^ ((L + 1) * (2 * 2 ^ L)) := by rw [pow_mul 2 (L + 1), ← matrix_linear_eq_lem_9940]
  have hp : (N + 1) ^ (2 * 2 ^ L) ≤ (2 ^ (3 * L + 17)) ^ (2 * 2 ^ L) := Nat.pow_le_pow_left hN1 _
  calc (2 * (2 ^ L + 1) + 2) * N * (2 * 2 ^ L).factorial * (N + 1) ^ (2 * 2 ^ L)
      ≤ 2 ^ (L + 3) * 2 ^ (3 * L + 16) * 2 ^ ((L + 1) * (2 * 2 ^ L)) * (2 ^ (3 * L + 17)) ^
          (2 * 2 ^ L) := by
        gcongr
    _ = 2 ^ (L + 3 + (3 * L + 16) + (L + 1) * (2 * 2 ^ L) + (3 * L + 17) * (2 * 2 ^ L)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.pow_le_pow_right
        (by norm_num) (by ring_nf; omega)

theorem IsCardLePred44 : IsCoreArithmeticLePred398 := by
  intro j hj
  obtain ⟨core_arithmetic_eq_lem_23628, h4, h_lt_hyp_4⟩ := core_arithmetic_le_lem_3380 hj
  have hN := core_arithmetic_le_lem_66 (coreArithmeticDef_376 j)
  have hs : size j = (600 * j + 2) ^ 3 * (2 * (10 * (40 * (2 ^ coreArithmeticDef_376 j + 1) ^ 2) *
      (2 * coreArithmeticDef_376 j + 5)) +
      77 * (40 * (2 ^ coreArithmeticDef_376 j + 1) ^ 2) + 1) + 4 * PolynomialRingsNs1992.polynomialRingsDef_1092 2 (2 ^ coreArithmeticDef_376 j)
      (2 * (10 * (40 * (2 ^ coreArithmeticDef_376 j + 1) ^ 2) * (2 * coreArithmeticDef_376 j + 5)) + 77 *
          (40 * (2 ^ coreArithmeticDef_376 j + 1) ^ 2)) + 2 :=
    rfl
  rw [hs, show depth j = 2 ^ coreArithmeticDef_376 j from rfl]
  generalize 2 * (10 * (40 * (2 ^ coreArithmeticDef_376 j + 1) ^ 2) * (2 * coreArithmeticDef_376 j + 5)) +
    77 * (40 * (2 ^ coreArithmeticDef_376 j + 1) ^ 2) = N at hN ⊢
  generalize coreArithmeticDef_376 j = L at *
  have hκ := core_arithmetic_le_lem_4716 L N hN
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h_le_hyp_12380 : L < 2 ^ L := Nat.lt_two_pow_self
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 10) = 1024 * 2 ^ L := by ring
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have hr : 600 * j + 2 ≤ 2 ^ (L + 10) := by omega
  have hE : 6 * L + 47 ≤ (4 * L + 19) * (2 * 2 ^ L + 1) := by nlinarith
  have hF : (4 * L + 19) * (2 * 2 ^ L + 1) + 3 ≤ 48 * j * (2 ^ L + 1) := by
    generalize 2 ^ L = d at *
    have h_eq_hyp_5348 : 6 * d ≤ L * d := Nat.mul_le_mul_right d core_arithmetic_eq_lem_23628
    have h_le_hyp_12950 : (L + 2) * (d + 1) ≤ 4 * j * (d + 1) := Nat.mul_le_mul_right (d + 1) h4
    nlinarith
  have h_step_hyp_47216 : (600 * j + 2) ^ 3 * (N + 1) ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) :=
    calc (600 * j + 2) ^ 3 * (N + 1) ≤ (2 ^ (L + 10)) ^ 3 * 2 ^ (3 * L + 17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hN1
      _ = 2 ^ (6 * L + 47) := by
        have h : (L + 10) * 3 + (3 * L + 17) = 6 * L + 47 := by ring
        rw [← pow_mul, ← pow_add, h]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE
  have val_fld_1424 : 1 ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.one_le_two_pow
  have matrix_linear_eq_lem_9940 : 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) = 8 * 2 ^
      ((4 * L + 19) * (2 * 2 ^ L + 1)) := by ring
  calc _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hF

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
