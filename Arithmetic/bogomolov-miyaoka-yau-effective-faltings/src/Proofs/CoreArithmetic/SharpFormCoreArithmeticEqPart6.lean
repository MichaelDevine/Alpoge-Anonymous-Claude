import Proofs.WittSubspace.SharpFormWittSubspacePred8
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

namespace Arithmetic2.V.SharpForm
open AbcStatement (tower)

namespace CoreArithmeticNs3520

theorem core_arithmetic_eq_lem_17144 (a β : ℕ) : Nat.log 2 (wittSubspaceDef_326 a β) = (a + 11) ^ 163 * (β + 1) :=
  Nat.log_pow (by norm_num) _

theorem polynomial_rings_eq_lem_1460 (a β : ℕ) :
    absDef_278 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [absDef_278, polynomialRingsDef_442, core_arithmetic_eq_lem_17144, ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = R
  rw [show 32 ^ (0 + 2) * (R + 6) * 4 = 4096 * (R + 6) by ring]

theorem core_arithmetic_le_lem_5978 (l : ℕ) : sumDef_256 (2 ^ l) 9 ≤ 2 ^ (9 * (l + 11)) := by
  have h : 1000 * (2 ^ l + 1) ≤ 2 ^ (l + 11) := by
    have h1 := Nat.one_le_two_pow (n := l)
    have h2 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [pow_add, h2]
    omega
  rw [sumDef_256, mul_comm 9, pow_mul]
  exact Nat.pow_le_pow_left h 9

theorem log_le_lem_12 (hM : IsMatrixLinearLePred154) (a β : ℕ) :
    depth a β ≤ 2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) := by
  rw [depth, polynomial_rings_eq_lem_1460, pow_add]
  refine Nat.mul_le_mul (core_arithmetic_le_lem_5978 _) ?_
  have h := hM.2 (a ^ 2 + 1) (2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)))
  rwa [Nat.log_pow (by norm_num), show a ^ 2 + 1 + 1 = a ^ 2 + 2 by ring] at h

theorem core_arithmetic_lt_lem_772 (a : ℕ) :
    24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3) < 10 ^ 4 * (a + 1) ^ 3 := by
  nlinarith [Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]

theorem core_arithmetic_lt_lem_468 (a : ℕ) :
    2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) := by
  have hx : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
  have matrix_linear_eq_lem_8308 : 2 ^ (a + 5) = 2 ^ (a + 1) * 16 := by ring
  have artin_galois_ne_zero_lem_828 : 2 ^ (2 * a + 10) = 2 ^ (a + 1) * 2 ^ (a + 1) * 256 := by ring
  have matrix_linear_eq_lem_9940 : 2 ^ (2 * a + 3) = 2 ^ (a + 1) * 2 ^ (a + 1) * 2 := by ring
  have h1 : a + 11 ≤ 2 ^ (a + 5) := by rw [matrix_linear_eq_lem_8308]; omega
  have h2 : 100 * (a ^ 2 + 2) ≤ 2 ^ (2 * a + 10) := by
    rw [artin_galois_ne_zero_lem_828]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h3 : 2 * a ^ 2 + 2 ≤ 2 ^ (2 * a + 3) := by
    rw [matrix_linear_eq_lem_9940]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h4 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) ≤ 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2))) := by
    rw [pow_mul 2]; exact Nat.pow_le_pow_left h2 _
  have h5 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10 ≤
      2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) := by
    have core_arithmetic_eq_lem_23628 := Nat.one_le_two_pow (n := (2 * a + 10) * (10 * (a ^ 2 + 2)))
    have h7 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [pow_add, h7]
    omega
  have h_dvd_hyp_98 : (a + 11) ^ 652 ≤ 2 ^ ((a + 5) * 652) := by
    rw [pow_mul]; gcongr
  calc 2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2)
      ≤ 2 ^ 24 * 2 ^ ((a + 5) * 652) * 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) * 2 ^ (2 * a + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h_dvd_hyp_98) h5) h3
    _ = 2 ^ (24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ < 2 ^ (10 ^ 4 * (a + 1) ^ 3) := Nat.pow_lt_pow_right (by norm_num) (core_arithmetic_lt_lem_772 a)

theorem matrix_linear_lt_lem_260 {R l M q A c B : ℕ} (hR : 1 ≤ R) (hl : l = 4096 * (R + 6)) (hq : 1 ≤ q)
    (hA : R ≤ A * c) (hB : 2 ^ 24 * A * (M + 10) * q < B) (hc : 1 ≤ c) :
    (9 * (l + 11) + M * (l + 3)) * q + l < B * c := by
  have e2 : l ≤ q * (l + 11) := by nlinarith
  have matrix_linear_eq_lem_9940 : M * (l + 3) * q ≤ M * (l + 11) * q := by gcongr; norm_num
  have matrix_linear_eq_lem_662 : l + 11 ≤ 2 ^ 24 * (A * c) := by
    generalize A * c = y at hA
    omega
  calc (9 * (l + 11) + M * (l + 3)) * q + l
      ≤ (M + 10) * q * (l + 11) := by nlinarith
    _ ≤ (M + 10) * q * (2 ^ 24 * (A * c)) := Nat.mul_le_mul_left _ matrix_linear_eq_lem_662
    _ = 2 ^ 24 * A * (M + 10) * q * c := by ring
    _ < B * c := Nat.mul_lt_mul_of_pos_right hB hc

theorem core_arithmetic_le_lem_4658 (a β : ℕ) :
    (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) *
        (2 * a ^ 2 + 2) + 4096 * ((a + 11) ^ 163 * (β + 1) + 6) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1) := by
  have hR : 1 ≤ (a + 11) ^ 163 * (β + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hA : (a + 11) ^ 163 * (β + 1) ≤ (a + 11) ^ 652 * (β + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  exact matrix_linear_lt_lem_260 hR rfl (by omega) hA (core_arithmetic_lt_lem_468 a) (Nat.succ_pos β)

theorem core_arithmetic_lt_lem_124 (hM : IsMatrixLinearLePred154) (a β : ℕ) :
    wittSubspaceDef_460 a β < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
  calc wittSubspaceDef_460 a β
      ≤ (2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
          (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)))
            ^ (2 * a ^ 2 + 2) * 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
        rw [wittSubspaceDef_460, polynomial_rings_eq_lem_1460]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (log_le_lem_12 hM a β) _)
    _ < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (core_arithmetic_le_lem_4658 a β)

theorem core_arithmetic_lt_lem_320 (hM : IsMatrixLinearLePred154) (a β : ℕ) : (a + 11) ^ 163 * (β + 1) < wittSubspaceDef_460 a β := by
  have hpos : 0 < depth a β :=
    Nat.mul_pos (abelian_heights_le_lem_298 _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1
  have hR : ∀ R : ℕ, R ≤ 4096 * (R + 6) := fun R => by nlinarith
  calc (a + 11) ^ 163 * (β + 1) ≤ 4096 * ((a + 11) ^ 163 * (β + 1) + 6) := hR _
    _ < absDef_278 a β := by rw [polynomial_rings_eq_lem_1460]; exact Nat.lt_two_pow_self
    _ ≤ wittSubspaceDef_460 a β := by
        rw [wittSubspaceDef_460]; exact Nat.le_mul_of_pos_left _ (pow_pos hpos _)

theorem abelian_heights_le_of_log_lem_6 {R L T : ℕ} (h_step_hyp_21180 : R < L) (h_ne_zero_hyp_832 : L < 2 ^ T) : 2 ^ R * (1 + 2 ^ size L) ≤ tower 4 T := by
  have hRs : R + 1 ≤ size L := h_step_hyp_21180.trans_le (abelian_heights_le_lem_18 L)
  have hs : 1 + 2 ^ size L ≤ 2 ^ (size L + 1) := by
    have := Nat.one_le_two_pow (n := size L); rw [pow_succ]; omega
  have h2s : size L + size L = 2 ^ (2 ^ L + 1) := by rw [size, pow_succ]; ring
  have val_fld_5668 : 2 ^ L + 1 ≤ 2 ^ 2 ^ T :=
    calc 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
          have := Nat.one_le_two_pow (n := L); rw [pow_succ]; omega
      _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) h_ne_zero_hyp_832
  calc 2 ^ R * (1 + 2 ^ size L) ≤ 2 ^ R * 2 ^ (size L + 1) := Nat.mul_le_mul_left _ hs
    _ = 2 ^ (R + 1 + size L) := by rw [← pow_add, add_comm (size L) 1, ← add_assoc]
    _ ≤ 2 ^ (size L + size L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ 2 ^ (2 ^ L + 1) := by rw [h2s]
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ T :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) val_fld_5668)
    _ = tower 4 T := rfl

end CoreArithmeticNs3520

open CoreArithmeticNs3520 in
theorem core_arithmetic_eq_lem_14228 : CoreArithmeticNs3520 := by
  intro hM a β
  have h_ne_zero_hyp_832 := core_arithmetic_lt_lem_124 hM a β
  have h_step_hyp_21180 := core_arithmetic_lt_lem_320 hM a β
  rw [wittSubspaceDef_326, wittSubspaceDef_220]
  exact abelian_heights_le_of_log_lem_6 h_step_hyp_21180 h_ne_zero_hyp_832

end Arithmetic2.V.SharpForm
