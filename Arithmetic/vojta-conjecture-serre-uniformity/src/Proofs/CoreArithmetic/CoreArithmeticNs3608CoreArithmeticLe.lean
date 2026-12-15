module
public import Proofs.PolynomialRings.TowerBoundsPolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs288LogAbsLe

public section

namespace Arithmetic2.TowerBounds.CoreArithmeticNs3608
open AbcStatement Arithmetic2.PolynomialRingsNs1842 Arithmetic2.PolynomialRingsNs1842.CoreArithmeticNs288

private theorem core_arithmetic_le_lem_3212 (g r κ : ℕ) (hκ : κ ≤ g) :
    10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 + 5 ≤ 10 ^ 27 * (g + r + 1) ^ 4 := by
  have h_finrank_le_hyp_86 : κ * r ≤ g * r := Nat.mul_le_mul_right r hκ
  have h1 : 4 * (g + 1) ^ 2 + κ * r + 1 ≤ 9 * (g + r + 1) ^ 2 := by nlinarith
  have h2 : (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 ≤ 81 * (g + r + 1) ^ 4 :=
    calc _ ≤ (9 * (g + r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 81 * (g + r + 1) ^ 4 := by ring
  have h3 : 1 ≤ (g + r + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = u at h2 ⊢
  generalize (g + r + 1) ^ 4 = s at h2 h3 ⊢
  omega

private theorem core_arithmetic_le_lem_5770 (g κ r : ℕ) :
    3 * (g + 2) ^ 3 ≤ 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := by
  have h1 : (g + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 + κ * r + 1 := by omega
  have h2 : ((g + 1) ^ 2) ^ 2 ≤ (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (g + 2) ^ 3 ≤ 8 * ((g + 1) ^ 2) ^ 2 := by
    have h4 : (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := h4
      _ = 8 * (g + 1) ^ 3 := by ring
      _ ≤ 8 * ((g + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h5
  generalize (g + 2) ^ 3 = a at h3 ⊢
  generalize ((g + 1) ^ 2) ^ 2 = b at h2 h3
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = c at h2 ⊢
  omega

theorem abelian_heights_le_lem_6 {g a κ r : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * artinGaloisDef_874 (4 * (g + 1) ^ 2 + κ * r) + (g * finrankLogDef_4 g + (a + 1) * (g * finrankLogDef_4 g)) +
      finrankLogDef_4 g ≤ artinGaloisDef_770 (g + r) := by
  have hY := core_arithmetic_le_lem_3212 g r κ hκ
  have hG := core_arithmetic_le_lem_5770 g κ r
  generalize hy : 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = y at hY hG
  have hB : artinGaloisDef_874 (4 * (g + 1) ^ 2 + κ * r) ≤ tower 8 y := by rw [← hy]; exact le_rfl
  have hgy : g + 2 ≤ y := by
    have : g + 2 ≤ 3 * (g + 2) ^ 3 := by nlinarith [Nat.one_le_pow 2 (g + 2) (by omega)]
    omega
  have hS : finrankLogDef_4 g ≤ tower 8 y :=
    core_arithmetic_le_lem_4664 (core_arithmetic_le_lem_5130 (log_abs_le_lem_124 0 _)) (by norm_num) hG
  have h_le_hyp_14452 : κ ≤ tower 8 y := core_arithmetic_le_lem_5356 (by omega)
  have h_step_hyp_11018 : g ≤ tower 8 y := core_arithmetic_le_lem_5356 (by omega)
  have hay : a + 1 ≤ tower 8 y := core_arithmetic_le_lem_5356 (by omega)
  have t1 : κ * artinGaloisDef_874 (4 * (g + 1) ^ 2 + κ * r) ≤ tower 8 (y + 1) :=
    core_arithmetic_le_lem_2742 (h := 6) h_le_hyp_14452 hB (by omega) (by omega)
  have coeffSumDef_6 : g * finrankLogDef_4 g ≤ tower 8 (y + 1) :=
    core_arithmetic_le_lem_2742 (h := 6) h_step_hyp_11018 hS (by omega) (by omega)
  have t2 : (a + 1) * (g * finrankLogDef_4 g) ≤ tower 8 (y + 2) :=
    core_arithmetic_le_lem_2742 (h := 6) hay coeffSumDef_6 (by omega) (by omega)
  have matrix_linear_le_lem_2088 := core_arithmetic_le_lem_3702 (h := 7) coeffSumDef_6 t2 (z := y + 3) (by omega) (by omega)
  have matrix_linear_lt_lem_352 := core_arithmetic_le_lem_3702 (h := 7) t1 matrix_linear_le_lem_2088 (z := y + 4) (by omega) (by omega)
  have matrix_linear_eq_lem_12402 := core_arithmetic_le_lem_3702 (h := 7) matrix_linear_lt_lem_352 hS (z := y + 5) (by omega) (by omega)
  exact matrix_linear_eq_lem_12402.trans (abs_eq_lem_236 8 hY)

theorem core_arithmetic_le_lem_4886 {g κ r : ℕ} (hκ : κ ≤ g) :
    artinGaloisDef_874 (4 * (g + 1) ^ 2 + κ * r) ≤ artinGaloisDef_770 (g + r) :=
  abs_eq_lem_236 8 ((Nat.le_add_right _ 5).trans (core_arithmetic_le_lem_3212 g r κ hκ))

theorem core_arithmetic_le_lem_2692 {g a κ : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * artinGaloisDef_874 (4 * (g + 1) ^ 2) + (g * finrankLogDef_4 g + (a + 1) * (g * finrankLogDef_4 g)) ≤
      artinGaloisDef_770 g := by
  have h := abelian_heights_le_lem_6 (r := 0) ha hκ
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem core_arithmetic_le_lem_4794 (g : ℕ) : artinGaloisDef_874 (4 * (g + 1) ^ 2) ≤ artinGaloisDef_770 g := by
  have h := core_arithmetic_le_lem_4886 (g := g) (κ := 0) (r := 0) (Nat.zero_le g)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem core_arithmetic_le_lem_1826 (g : ℕ) : tower 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ artinGaloisDef_770 g := by
  refine core_arithmetic_le_lem_4664 le_rfl (by norm_num) ?_
  have h1 : (g + 1) ^ 2 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 1) ^ 2 = u at h1 h2 ⊢
  generalize (g + 1) ^ 4 = s at h1 ⊢
  omega

theorem core_arithmetic_le_lem_1696 {g g' : ℕ} (h : g ≤ g') : artinGaloisDef_770 g ≤ artinGaloisDef_770 g' :=
  abs_eq_lem_236 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end Arithmetic2.TowerBounds.CoreArithmeticNs3608
