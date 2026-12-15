import Proofs.CoreArithmetic.WSchemesCurvesNs264
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs2046.W
open UniformPoints2.W

theorem abs_sum_eq_lem_10 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (ArtinGaloisNs2070 : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    n + 1 + M (n + 1) ≤ SchemesCurvesNs264 7 (100 ^ 8 + 3) (n + M n) := by
  have h1 : AbelianHeightsNs314 7 (100 ^ 8) (n + M n) (f n (M n)) := fb n (M n)
  have h2 : AbelianHeightsNs314 7 (100 ^ 8) (n + M n) (M n) := AbelianHeightsNs314.coreArithmeticDef_56 (Nat.le_add_left _ _)
  have h3 : AbelianHeightsNs314 7 (100 ^ 8 + 1) (n + M n) n := AbelianHeightsNs314.coreArithmeticDef_56 (Nat.le_add_right _ _)
  have h4 : AbelianHeightsNs314 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) (n + f n (M n) * M n + 1) := AbelianHeightsNs314.computable_eq_lem_30 (AbelianHeightsNs314.add h3 (AbelianHeightsNs314.mul h1 h2))
  calc n + 1 + M (n + 1) = n + f n (M n) * M n + 1 := by rw [ArtinGaloisNs2070]; ring
    _ ≤ SchemesCurvesNs264 7 (100 ^ 8 + 1 + 1 + 1) (n + M n) := h4
    _ ≤ SchemesCurvesNs264 7 (100 ^ 8 + 3) (n + M n) := core_arithmetic_le_lem_1754 le_rfl (by norm_num) le_rfl

theorem core_arithmetic_le_lem_3534 : 100 ^ 8 + 12 ≤ ack 8 1 := by
  have e : ack 8 1 = ack 7 (ack 8 0) := ack_succ_succ 7 0
  have h0 : 250 ≤ ack 8 0 := (matrix_linear_mem_of_mvpoly_poly_lem_134 (k := 8) (x := 0) (by norm_num)).2
  rw [e]
  calc 100 ^ 8 + 12 ≤ 252 ^ 252 := by norm_num
    _ ≤ (ack 8 0 + 2) ^ (ack 8 0 + 2) := (Nat.pow_le_pow_left (by omega) 252).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 7 (ack 8 0) := (matrix_linear_mem_of_mvpoly_poly_lem_134 (k := 7) (by norm_num)).1

theorem core_arithmetic_eq_lem_90 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (ArtinGaloisNs2070 : ∀ n, M (n + 1) = f n (M n) * M n) :
    ∀ n, SchemesCurvesNs264 7 8 (n + 1 + M (n + 1)) ≤ ack 9 (n + 1) := by
  intro n
  induction n with
  | zero =>
    have s := abs_sum_eq_lem_10 fb ArtinGaloisNs2070 0
    rw [M0] at s
    have e1 : ack 9 (0 + 1) = ack 8 (ack 9 0) := ack_succ_succ 8 0
    have e0 : ack 9 0 = ack 8 1 := ack_succ_zero 8
    calc SchemesCurvesNs264 7 8 (0 + 1 + M (0 + 1)) ≤ SchemesCurvesNs264 7 8 (SchemesCurvesNs264 7 (100 ^ 8 + 3) (0 + 1)) := core_arithmetic_le_lem_1754 le_rfl le_rfl s
      _ = SchemesCurvesNs264 7 (8 + (100 ^ 8 + 3)) (0 + 1) := core_arithmetic_le_lem_1770
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (0 + 1)) := abs_le_lem_2218
      _ ≤ ack 8 (ack 8 1) := ack_mono_right 8 (by linarith [core_arithmetic_le_lem_3534])
      _ = ack 9 (0 + 1) := by rw [e1, e0]
  | succ n ih =>
    have s := abs_sum_eq_lem_10 fb ArtinGaloisNs2070 (n + 1)
    have t : AbelianHeightsNs314 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8) := AbelianHeightsNs314.pow (AbelianHeightsNs314.abelian_heights_le_lem_14 (j := 0)) (AbelianHeightsNs314.abelian_heights_le_lem_14 (j := 0))
    have u : AbelianHeightsNs314 7 (0 + 1 + 1 + 1 + 1) (n + 1 + M (n + 1)) (100 ^ 8 + (n + 1 + M (n + 1)) + 11) :=
      AbelianHeightsNs314.add (AbelianHeightsNs314.add t (AbelianHeightsNs314.coreArithmeticDef_56 le_rfl)) (AbelianHeightsNs314.abelian_heights_le_lem_14 (j := 0 + 1 + 1))
    have hx : 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) ≤ SchemesCurvesNs264 7 8 (n + 1 + M (n + 1)) := by
      calc 8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1)) = 100 ^ 8 + (n + 1 + M (n + 1)) + 11 := by ring
        _ ≤ SchemesCurvesNs264 7 8 (n + 1 + M (n + 1)) := AbelianHeightsNs314.mono u (by norm_num)
    have e : ack 9 (n + 1 + 1) = ack 8 (ack 9 (n + 1)) := ack_succ_succ 8 (n + 1)
    calc SchemesCurvesNs264 7 8 (n + 1 + 1 + M (n + 1 + 1)) ≤ SchemesCurvesNs264 7 8 (SchemesCurvesNs264 7 (100 ^ 8 + 3) (n + 1 + M (n + 1))) := core_arithmetic_le_lem_1754 le_rfl le_rfl s
      _ = SchemesCurvesNs264 7 (8 + (100 ^ 8 + 3)) (n + 1 + M (n + 1)) := core_arithmetic_le_lem_1770
      _ ≤ ack 8 (8 + (100 ^ 8 + 3) + (n + 1 + M (n + 1))) := abs_le_lem_2218
      _ ≤ ack 8 (ack 9 (n + 1)) := ack_mono_right 8 (le_trans hx ih)
      _ = ack 9 (n + 1 + 1) := e.symm

theorem IsMvpolyPolyCardExistsPred10 {f : ℕ → ℕ → ℕ} (fb : ∀ n m, f n m ≤ E (100 ^ 8) (n + m)) {M : ℕ → ℕ} (M0 : M 0 = 1) (ArtinGaloisNs2070 : ∀ n, M (n + 1) = f n (M n) * M n) (n : ℕ) :
    (n + 2) * (M (n + 1) + 1) ^ 2 ≤ ack 9 (n + 1) := by
  have a : AbelianHeightsNs314 7 (0 + 1 + 1) (n + 1 + M (n + 1)) (n + 1 + 1) := AbelianHeightsNs314.mono (AbelianHeightsNs314.computable_eq_lem_30 (j := 0) (AbelianHeightsNs314.coreArithmeticDef_56 (Nat.le_add_right _ _))) (by norm_num)
  have b : AbelianHeightsNs314 7 (0 + 1) (n + 1 + M (n + 1)) (M (n + 1) + 1) := AbelianHeightsNs314.computable_eq_lem_30 (j := 0) (AbelianHeightsNs314.coreArithmeticDef_56 (Nat.le_add_left _ _))
  have h : AbelianHeightsNs314 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) ((n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1))) := AbelianHeightsNs314.mul a (AbelianHeightsNs314.mul b b)
  calc (n + 2) * (M (n + 1) + 1) ^ 2 = (n + 1 + 1) * ((M (n + 1) + 1) * (M (n + 1) + 1)) := by ring
    _ ≤ SchemesCurvesNs264 7 (0 + 1 + 1 + 1) (n + 1 + M (n + 1)) := h
    _ ≤ SchemesCurvesNs264 7 8 (n + 1 + M (n + 1)) := core_arithmetic_le_lem_1754 le_rfl (by norm_num) le_rfl
    _ ≤ ack 9 (n + 1) := core_arithmetic_eq_lem_90 fb M0 ArtinGaloisNs2070 n
end UniformPoints2.CoreArithmeticNs2046.W
