import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic1638
import Mathlib.Tactic.Linarith

namespace Arithmetic2.FixedDegree

private theorem core_arithmetic_le_lem_2410 {y : ℕ} (hy : 1 ≤ y) : 3 * y + 3 + 2 ≤ (y + 2) ^ 2 := by
  nlinarith

private theorem core_arithmetic_le_lem_6388 {y : ℕ} (hy : 1 ≤ y) (E : ℕ) :
    (3 * y + 3 + 2) ^ (6 * E) ≤ (y + 2) ^ (12 * E) := by
  calc (3 * y + 3 + 2) ^ (6 * E) ≤ ((y + 2) ^ 2) ^ (6 * E) :=
        Nat.pow_le_pow_left (core_arithmetic_le_lem_2410 hy) _
    _ = (y + 2) ^ (12 * E) := by rw [← pow_mul]; congr 1; ring

theorem core_arithmetic_le_lem_2418 {y : ℕ} (hy : 1 ≤ y) :
    (3 * y + 3 + 2) ^ (6 * 10 ^ 18) ≤ (y + 2) ^ (2 * 10 ^ 19) := by
  rw [show (2 : ℕ) * 10 ^ 19 = 20 * 10 ^ 18 by norm_num]
  generalize 10 ^ 18 = E
  exact (core_arithmetic_le_lem_6388 hy E).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem core_arithmetic_le_lem_2674 {T g A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A) :
    coreArithmeticDef_1638 T g ≤ (g + 2) ^ (A + 2) := by
  unfold coreArithmeticDef_1638
  have h1 : T * (g + 1) ≤ (g + 2) ^ (A + 1) := by
    rw [pow_succ]; exact Nat.mul_le_mul hT (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ (g + 2) (A + 1)]
  generalize (g + 2) ^ (A + 1) = P at h1 h2 ⊢
  nlinarith

private theorem core_arithmetic_le_lem_6146 {T g n A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hn : n ≤ g) :
    coreArithmeticDef_686 T g n + 2 ≤ (g + 2) ^ (A + 7) := by
  unfold coreArithmeticDef_686
  have hm : n * g + g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h1 : coreArithmeticDef_1638 T g * (n * g + g + 1) ≤ (g + 2) ^ (A + 4) := by
    rw [show A + 4 = (A + 2) + 2 by omega, pow_add]
    exact Nat.mul_le_mul (core_arithmetic_le_lem_2674 hT hA) hm
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [show A + 7 = (A + 4) + 3 by omega, pow_add]
  generalize coreArithmeticDef_1638 T g * (n * g + g + 1) = s at h1
  generalize (g + 2) ^ (A + 4) = P at h1 h2 ⊢
  nlinarith [Nat.mul_le_mul_left g h1, Nat.zero_le (P * g ^ 3), Nat.zero_le (P * g ^ 2),
    Nat.zero_le (P * g)]

private theorem core_arithmetic_le_lem_5288 {T g n A : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A) (hn : n ≤ g) :
    g + n + g + coreArithmeticDef_1638 T g + 2 ≤ (g + 2) ^ (A + 7) := by
  have ht := core_arithmetic_le_lem_2674 hT hA
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (g + 2) ^ (A + 2) * 2 ≤ (g + 2) ^ (A + 7) := by
    rw [show A + 7 = (A + 2) + 5 by omega, pow_add (g + 2) (A + 2) 5]
    exact Nat.mul_le_mul_left _
      ((show 2 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 5))
  nlinarith

private theorem core_arithmetic_le_lem_2458 {T g n len A L : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hn : n ≤ g) (hlen : len ≤ L) :
    coreArithmeticDef_990 T g n len ≤ ((g + 2) ^ (A + 7)) ^ (10 * (L + 1)) := by
  unfold coreArithmeticDef_990
  have hD : 1 ≤ (g + 2) ^ (A + 7) := Nat.one_le_pow _ _ (by omega)
  calc ((g + n + g + coreArithmeticDef_1638 T g + 2) * (coreArithmeticDef_686 T g n + 2) ^ len) ^ 10
        ≤ ((g + 2) ^ (A + 7) * ((g + 2) ^ (A + 7)) ^ len) ^ 10 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (core_arithmetic_le_lem_5288 hT hA hn)
          (Nat.pow_le_pow_left (core_arithmetic_le_lem_6146 hT hA hn) _)) _
    _ = ((g + 2) ^ (A + 7)) ^ (10 * (len + 1)) := by
        rw [← pow_succ', ← pow_mul, mul_comm]
    _ ≤ ((g + 2) ^ (A + 7)) ^ (10 * (L + 1)) := Nat.pow_le_pow_right hD (by omega)

private theorem core_arithmetic_le_lem_2288 {T g n len A L : ℕ} (hT : T ≤ (g + 2) ^ A) (hA : 1 ≤ A)
    (hg : 1 ≤ g) (hn : n ≤ g) (hlen : len ≤ L) :
    IsCoreArithmeticLePred42 T g n len + 2 ≤ (g + 2) ^ ((A + 7) * (30 * (L + 1) + 1)) := by
  unfold IsCoreArithmeticLePred42
  have hc := core_arithmetic_le_lem_2458 hT hA hn hlen
  have ht := core_arithmetic_le_lem_2674 hT hA
  have h7 : (g + 2) ^ (A + 2) ≤ (g + 2) ^ (A + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (A + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ≤ (g + 2) ^ (A + 7) := le_trans (by nlinarith) hsq
  rw [pow_mul]
  generalize (g + 2) ^ (A + 7) = D at hc h7 hsq h3 ⊢
  have hc3 : coreArithmeticDef_990 T g n len ^ 3 ≤ D ^ (30 * (L + 1)) := by
    rw [show 30 * (L + 1) = 10 * (L + 1) * 3 by ring, pow_mul]
    exact Nat.pow_le_pow_left hc 3
  have hU : D ≤ D ^ (30 * (L + 1)) := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ (30 * (L + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ D (30 * (L + 1))]
  generalize D ^ (30 * (L + 1)) = U at hc3 hU ⊢
  nlinarith

private theorem core_arithmetic_le_lem_6780 {A E X y : ℕ} (hA : A ≤ 12 * E) (hE : 2 ≤ E)
    (hX : X ≤ (y + 2) ^ (12 * E)) :
    A + (A + 7) * (30 * (y + 1) + 1) * X ≤ (y + 2) ^ (20 * E) := by
  have hS : 1 ≤ (y + 2) ^ (12 * E) := Nat.one_le_pow _ _ (by omega)
  have deriv_coeff_nat_deg_le_lem_6 : 1024 * E ≤ (y + 2) ^ (E + 10) := by
    calc 1024 * E ≤ 1024 * 2 ^ E := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ = 2 ^ (E + 10) := by rw [pow_add]; ring
      _ ≤ (y + 2) ^ (E + 10) := Nat.pow_le_pow_left (by omega) _
  have h_eq_hyp_6070 : (y + 2) ^ (E + 10) * (y + 2) ≤ (y + 2) ^ (8 * E) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (y + 2) ^ (20 * E) = (y + 2) ^ (8 * E) * (y + 2) ^ (12 * E) := by
    rw [← pow_add]; congr 1; ring
  have hQ : (A + 7) * (30 * (y + 1) + 1) ≤ 19 * E * (31 * (y + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hsplit]
  generalize (y + 2) ^ (12 * E) = S at hX hS ⊢
  generalize (y + 2) ^ (E + 10) = R at deriv_coeff_nat_deg_le_lem_6 h_eq_hyp_6070
  generalize (y + 2) ^ (8 * E) = V at h_eq_hyp_6070 ⊢
  have h1 : (A + 7) * (30 * (y + 1) + 1) * X ≤ 19 * E * (31 * (y + 2)) * S := Nat.mul_le_mul hQ hX
  have h2 : 1024 * E * (y + 2) ≤ V := le_trans (Nat.mul_le_mul_right _ deriv_coeff_nat_deg_le_lem_6) h_eq_hyp_6070
  have h3 : 1024 * E * (y + 2) * S ≤ V * S := Nat.mul_le_mul_right _ h2
  nlinarith [Nat.zero_le (E * y * S), Nat.zero_le (E * S)]

private theorem core_arithmetic_le_lem_1022 {T g n len y K E : ℕ} (hT : T ≤ (2 * g + 6) ^ K)
    (hK1 : 1 ≤ K) (hK : K ≤ 6 * E) (hE : 2 ≤ E) (hn : n ≤ y) (hlen : len ≤ y) (hy : y ≤ g)
    (hy1 : 1 ≤ y) :
    T * (IsCoreArithmeticLePred42 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * E)) ≤
      (g + 2) ^ ((y + 2) ^ (20 * E)) := by
  have hg : 1 ≤ g := hy1.trans hy
  have hT' : T ≤ (g + 2) ^ (2 * K) := by
    refine hT.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hk := core_arithmetic_le_lem_2288 hT' (by omega) hg (hn.trans hy) hlen
  have hX := core_arithmetic_le_lem_6388 hy1 E
  have matrix_linear_eq_lem_5150 := core_arithmetic_le_lem_6780 (A := 2 * K) (by omega) hE hX
  calc T * (IsCoreArithmeticLePred42 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * E))
        ≤ (g + 2) ^ (2 * K) *
            ((g + 2) ^ ((2 * K + 7) * (30 * (y + 1) + 1))) ^ ((3 * y + 3 + 2) ^ (6 * E)) :=
        Nat.mul_le_mul hT' (Nat.pow_le_pow_left hk _)
    _ = (g + 2) ^ (2 * K + (2 * K + 7) * (30 * (y + 1) + 1) * (3 * y + 3 + 2) ^ (6 * E)) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ (g + 2) ^ ((y + 2) ^ (20 * E)) := Nat.pow_le_pow_right (by omega) matrix_linear_eq_lem_5150

theorem core_arithmetic_le_lem_4318 {T g n len y : ℕ} (hT : T ≤ (2 * g + 6) ^ 11 ^ 18) (hn : n ≤ y)
    (hlen : len ≤ y) (hy : y ≤ g) (hy1 : 1 ≤ y) :
    T * (IsCoreArithmeticLePred42 T g n len + 2) ^ ((3 * y + 3 + 2) ^ (6 * 10 ^ 18)) ≤
      (g + 2) ^ ((y + 2) ^ (2 * 10 ^ 19)) := by
  have hK1 : 1 ≤ (11 : ℕ) ^ 18 := by norm_num
  have hK : (11 : ℕ) ^ 18 ≤ 6 * 10 ^ 18 := by norm_num
  have hE : 2 ≤ (10 : ℕ) ^ 18 := by norm_num
  rw [show (2 : ℕ) * 10 ^ 19 = 20 * 10 ^ 18 by norm_num]
  generalize 11 ^ 18 = K at hT hK1 hK
  generalize 10 ^ 18 = E at hK hE ⊢
  exact core_arithmetic_le_lem_1022 hT hK1 hK hE hn hlen hy hy1

end Arithmetic2.FixedDegree
