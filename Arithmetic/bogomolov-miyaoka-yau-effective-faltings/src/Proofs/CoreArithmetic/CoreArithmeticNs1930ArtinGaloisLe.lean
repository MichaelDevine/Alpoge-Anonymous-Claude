import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs1930

theorem artin_galois_le_lem_988 : Monotone ex := by
  intro a b h
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem core_arithmetic_le_lem_5350 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := by
  unfold ex
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem core_arithmetic_le_lem_1502 (n : ℕ) : 2 * n + 1 ≤ ex n := by
  have := core_arithmetic_le_lem_5350 n
  nlinarith

theorem mono_le_lem_126 (g : ℕ) : Monotone fun k => ex^[k] g := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [Function.iterate_succ_apply']
  have := core_arithmetic_le_lem_1502 (ex^[k] g)
  omega

def IsCoreArithmeticLePred510 (g : ℕ) : ℕ := 8 * ex (ex (ex^[20 * (9 * g + 3)] g))

theorem polynomial_rings_le_lem_1466 (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := core_arithmetic_le_lem_5350 g
    nlinarith
  have h2 : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    calc (4 * g + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex g) := core_arithmetic_le_lem_5350 _
  exact h2.trans (mono_le_lem_126 g (show 2 ≤ 20 * (9 * g + 3) by omega))

theorem core_arithmetic_le_lem_6490 (g : ℕ) : ex (ex (4 * g)) ≤ IsCoreArithmeticLePred510 g := by
  have h : 4 * g ≤ ex^[20 * (9 * g + 3)] g := by
    have := polynomial_rings_le_lem_1466 g
    nlinarith
  unfold IsCoreArithmeticLePred510
  have := artin_galois_le_lem_988 (artin_galois_le_lem_988 h)
  omega

theorem core_arithmetic_le_lem_3650 {m : ℕ} (hm : 2 ≤ m) : 8 * (m + 1) ^ 2 ≤ ex m := by
  unfold ex
  have h1 : (m + 2) ^ 4 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 16 ≤ (m + 2) ^ 2 := by nlinarith
  have h3 : (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
  nlinarith

theorem core_arithmetic_le_lem_6730 (g k : ℕ) : ex^[k + 1] g = ex (ex^[k] g) :=
  Function.iterate_succ_apply' ex k g

theorem core_arithmetic_le_lem_3540 (n : ℕ) : 2 ≤ ex n := by
  unfold ex
  calc 2 ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _

theorem mono_abs_le_lem_14 (n : ℕ) : n.factorial ≤ ex n := by
  unfold ex
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem core_arithmetic_le_lem_1180 {g : ℕ} (hg : 0 < g) : 20 * (9 * g + 3) + 5 ≤ ex^[9] g := by
  have h1 : 2 * g + 1 ≤ ex^[1] g := by
    rw [core_arithmetic_le_lem_6730]; exact core_arithmetic_le_lem_1502 g
  have h2 : 8 * (ex^[1] g + 1) ^ 2 ≤ ex^[2] g := by
    rw [core_arithmetic_le_lem_6730 g 1]; exact core_arithmetic_le_lem_3650 (by omega)
  have h3 : 8 * (ex^[2] g + 1) ^ 2 ≤ ex^[3] g := by
    rw [core_arithmetic_le_lem_6730 g 2]; exact core_arithmetic_le_lem_3650 (by nlinarith)
  have h_eq_hyp_32 : ex^[3] g ≤ ex^[9] g := mono_le_lem_126 g (by norm_num)
  nlinarith

theorem core_arithmetic_le_lem_5230 {g k : ℕ} (hg : 0 < g) (hk : k ≤ 20 * (9 * g + 3) + 5) : ex^[k] g ≤ IsPolynomialRingsEqPred900 g := by
  unfold IsPolynomialRingsEqPred900
  exact mono_le_lem_126 g (hk.trans (core_arithmetic_le_lem_1180 hg))

theorem core_arithmetic_le_lem_6762 (g : ℕ) :
    2 * IsCoreArithmeticLePred510 g + 1 ≤ ex^[20 * (9 * g + 3) + 3] g := by
  unfold IsCoreArithmeticLePred510
  have e2 : ex (ex (ex^[20 * (9 * g + 3)] g)) = ex^[20 * (9 * g + 3) + 2] g := by
    rw [core_arithmetic_le_lem_6730, core_arithmetic_le_lem_6730]
  rw [e2, core_arithmetic_le_lem_6730 g (20 * (9 * g + 3) + 2)]
  have hm : 2 ≤ ex^[20 * (9 * g + 3) + 2] g := by
    rw [core_arithmetic_le_lem_6730 g (20 * (9 * g + 3) + 1)]; exact core_arithmetic_le_lem_3540 _
  have := core_arithmetic_le_lem_3650 hm
  nlinarith

theorem core_arithmetic_le_lem_314 {g : ℕ} (hg : 0 < g) :
    5 * ((4 * g + 2) ^ 2 * (2 * IsCoreArithmeticLePred510 g + 1)) ≤ IsPolynomialRingsEqPred900 g := by
  set m := ex^[20 * (9 * g + 3) + 3] g with hm
  have hB := core_arithmetic_le_lem_6762 g
  have hsq : (4 * g + 2) ^ 2 ≤ m :=
    (polynomial_rings_le_lem_1466 g).trans (mono_le_lem_126 g (by omega))
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by rw [hm]; exact core_arithmetic_le_lem_6730 g _ ▸ core_arithmetic_le_lem_3540 _
  have core_arithmetic_exists_lem_630 : 8 * (m + 1) ^ 2 ≤ ex^[20 * (9 * g + 3) + 4] g := by
    rw [core_arithmetic_le_lem_6730]; exact core_arithmetic_le_lem_3650 matrix_linear_eq_zero_lem_508
  have mvpoly_poly_tot_deg_le_lem_206 : (4 * g + 2) ^ 2 * (2 * IsCoreArithmeticLePred510 g + 1) ≤ m * m := Nat.mul_le_mul hsq hB
  calc 5 * ((4 * g + 2) ^ 2 * (2 * IsCoreArithmeticLePred510 g + 1)) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[20 * (9 * g + 3) + 4] g := core_arithmetic_exists_lem_630
    _ ≤ IsPolynomialRingsEqPred900 g := core_arithmetic_le_lem_5230 hg (by omega)

theorem core_arithmetic_le_lem_5118 {g : ℕ} (hg : 0 < g) : (ex (IsCoreArithmeticLePred510 g) + 2) * (small g + 1) ≤ IsPolynomialRingsEqPred900 g := by
  have val_fld_2436 := core_arithmetic_le_lem_6762 g
  set k := 20 * (9 * g + 3) with hk
  have hB : IsCoreArithmeticLePred510 g ≤ ex^[k + 3] g := by omega
  have h_le_hyp_2736 : ex (IsCoreArithmeticLePred510 g) ≤ ex^[k + 4] g := by
    rw [core_arithmetic_le_lem_6730]; exact artin_galois_le_lem_988 hB
  have hs0 : 2 ≤ ex^[k] g := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', core_arithmetic_le_lem_6730]; exact core_arithmetic_le_lem_3540 _
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[k] g := polynomial_rings_le_lem_1466 g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[k + 1] g := by
    rw [core_arithmetic_le_lem_6730]
    have := core_arithmetic_le_lem_3650 hs0
    have e : (4 * g + 2) ^ 4 = (4 * g + 2) ^ 2 * (4 * g + 2) ^ 2 := by ring
    have := Nat.mul_le_mul hsq hsq
    nlinarith
  have h_step_hyp_47216 : small g ≤ ex^[k + 4] g := by
    unfold small
    calc ((4 * g + 2) ^ 4).factorial ≤ ex ((4 * g + 2) ^ 4) := mono_abs_le_lem_14 _
      _ ≤ ex (ex^[k + 1] g) := artin_galois_le_lem_988 h4
      _ = ex^[k + 2] g := (core_arithmetic_le_lem_6730 g (k + 1)).symm
      _ ≤ ex^[k + 4] g := mono_le_lem_126 g (by omega)
  set m := ex^[k + 4] g with hm
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by rw [hm]; exact core_arithmetic_le_lem_6730 g _ ▸ core_arithmetic_le_lem_3540 _
  have core_arithmetic_exists_lem_630 : 8 * (m + 1) ^ 2 ≤ ex^[k + 5] g := by
    rw [core_arithmetic_le_lem_6730]; exact core_arithmetic_le_lem_3650 matrix_linear_eq_zero_lem_508
  have mvpoly_poly_tot_deg_le_lem_206 : (ex (IsCoreArithmeticLePred510 g) + 2) * (small g + 1) ≤ (m + 2) * (m + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  calc (ex (IsCoreArithmeticLePred510 g) + 2) * (small g + 1) ≤ 8 * (m + 1) ^ 2 := by nlinarith
    _ ≤ ex^[k + 5] g := core_arithmetic_exists_lem_630
    _ ≤ IsPolynomialRingsEqPred900 g := core_arithmetic_le_lem_5230 hg (by omega)

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs1930
