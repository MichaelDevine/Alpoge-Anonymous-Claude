module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement

namespace CoreArithmeticNs1476

theorem abelian_heights_le_lem_140 {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by unfold naturalRadical; exact Nat.prod_primeFactors_dvd m)

theorem core_arithmetic_le_lem_1844 (m : ℕ) {N : ℕ} (hN : N ≠ 0) : naturalRadical (m ^ N) = naturalRadical m := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow m hN]

theorem sum_le_lem_16 {x z N : ℕ} (hN : N ≠ 0) (h : x ^ N ≤ z ^ N) : x ≤ z :=
  (Nat.pow_le_pow_iff_left hN).1 h

theorem core_arithmetic_le_lem_5430 {N X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : X ^ N + Y ^ N = Z ^ N) : 2 ≤ Z := by
  by_contra IsConvexMeasureExistsPred82
  have val_fld_588 : Z ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le Z) (by omega)
  have hX1 : 1 ≤ X ^ N := Nat.one_le_pow _ _ hX
  have h_le_hyp_11368 : 1 ≤ Y ^ N := Nat.one_le_pow _ _ hY
  omega

theorem core_arithmetic_le_lem_1130 {k N Z : ℕ} (IsConvexMeasureExistsPred82 : 2 ≤ Z) (h : Z ^ N ≤ k * Z ^ 6) : N < k + 7 := by
  by_contra hN
  replace hN : k + 7 ≤ N := Nat.le_of_not_lt hN
  have h_lt_hyp_1888 : 0 < Z ^ 6 := by positivity
  have hsplit : Z ^ N = Z ^ (N - 6) * Z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h1 : Z ^ (N - 6) ≤ k := by
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h h_lt_hyp_1888
  have h2 : 2 ^ (N - 6) ≤ Z ^ (N - 6) := Nat.pow_le_pow_left IsConvexMeasureExistsPred82 _
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (N - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end CoreArithmeticNs1476

open CoreArithmeticNs1476 in
theorem core_arithmetic_ne_zero_lem_770 : CoreArithmeticNs1476 := by
  intro K hK N X Y Z hX hY hXY hsum hN
  have val_fld_4070 : N ≠ 0 := by omega
  have hZ2 : 2 ≤ Z := core_arithmetic_le_lem_5430 hX hY hsum
  have hXZ : X ≤ Z := sum_le_lem_16 val_fld_4070 (by omega)
  have h_step_hyp_5020 : Y ≤ Z := sum_le_lem_16 val_fld_4070 (by omega)
  have h := hK 0 (X ^ N) (Y ^ N) (Z ^ N) (by positivity) (by positivity)
    (Nat.Coprime.pow N N hXY) hsum
  have matrix_linear_eq_lem_5150 : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [matrix_linear_eq_lem_5150, Real.rpow_natCast] at h
  have h_integral_hyp_2 : naturalRadical (X ^ N * Y ^ N * Z ^ N) ≤ Z ^ 3 := by
    rw [← mul_pow, ← mul_pow, core_arithmetic_le_lem_1844 _ val_fld_4070]
    calc naturalRadical (X * Y * Z) ≤ X * Y * Z := abelian_heights_le_lem_140 (by positivity)
      _ ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hXZ h_step_hyp_5020) le_rfl
      _ = Z ^ 3 := by ring
  have log_height_abs_le_lem : Z ^ N ≤ K 0 * naturalRadical (X ^ N * Y ^ N * Z ^ N) ^ 2 := by exact_mod_cast h
  have hbound : Z ^ N ≤ K 0 * Z ^ 6 := by
    calc Z ^ N ≤ K 0 * naturalRadical (X ^ N * Y ^ N * Z ^ N) ^ 2 := log_height_abs_le_lem
      _ ≤ K 0 * (Z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h_integral_hyp_2 2)
      _ = K 0 * Z ^ 6 := by ring
  have := core_arithmetic_le_lem_1130 hZ2 hbound
  omega

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
