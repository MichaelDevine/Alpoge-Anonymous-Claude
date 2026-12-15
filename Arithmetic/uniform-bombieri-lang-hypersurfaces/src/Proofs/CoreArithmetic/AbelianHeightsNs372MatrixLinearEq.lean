import Mathlib

set_option autoImplicit false

namespace AbelianHeightsNs372

def matrix_linear_eq_lem_60 (de l e m E P : ℕ) : ℕ :=
  2 * de + (m * (P * E * 2) + (e ^ 2 + e ^ 2) ^ 2 + 1) * (de + 1) +
    4 * (4 * l) * (2 * (1 + (2 * de + 2) ^ 2) + 2 * (e ^ 2) ^ 2 +
      2 * ((E + 32 * (e ^ 2) ^ 4) * 2 ^ E) * (2 * E.factorial) * 5) + de * e

theorem witt_subspace_le_lem_1034 {de l e m E : ℕ} (h₁ : de ≤ e) (h₂ : l ≤ e) (hm : e ^ 2 + e ^ 2 = m + 3) (h₃ : 1 ≤ m)
    (hE : 10 ^ 4 * (m + 3) ^ 4 ≤ E) :
    2 * (2 * (de * (matrix_linear_eq_lem_60 de l e m E ((2 ^ (E + 2)) ^ (E + 1) ^ m) + 1024)) ^ 1080) ≤ 2 ^ (E + 2) ^ (m + 2) := by
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = 2 ^ (E + 2) ^ (m + 1) := ⟨_, rfl⟩
  have up : ∀ a, a ≤ (E + 2) ^ (m + 1) → 2 ^ a ≤ Z := fun a h => IsConvexMeasureExistsPred82 ▸ Nat.pow_le_pow_right two_pos h
  have sq : E * E + E ≤ (E + 2) ^ (m + 1) :=
    le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ m + 1))
  have matrixDef_170 : 2 ^ E ≤ Z := up _ (by omega)
  have prop_fld_264 : E ≤ Z := Nat.lt_two_pow_self.le.trans matrixDef_170
  have IsMatrixLinearExistsPred640 : E.factorial ≤ Z := (Nat.factorial_le_pow E).trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
    (by rw [← pow_mul]; exact up _ (by omega)))
  have wittSubspaceDef_942 : (2 ^ (E + 2)) ^ (E + 1) ^ m ≤ Z := by
    rw [← pow_mul]
    exact up _ (by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have m1 : m + 3 ≤ (m + 3) ^ 2 := Nat.le_self_pow two_ne_zero _
  have log_sum_prod_exists_lem : (m + 3) ^ 2 ≤ (m + 3) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : e ≤ e ^ 2 := Nat.le_self_pow two_ne_zero _
  have e2 : (e ^ 2) ^ 2 ≤ (m + 3) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have matrix_linear_eq_lem_662 : (e ^ 2) ^ 4 ≤ (m + 3) ^ 4 := Nat.pow_le_pow_left (by omega) _
  have z₁ : de ≤ Z := by omega
  have z₂ : l ≤ Z := by omega
  have z₃ : e ≤ Z := by omega
  have h_le_hyp_1426 : m ≤ Z := by omega
  have h_le_hyp_2404 : (e ^ 2 + e ^ 2) ^ 2 ≤ Z := by rw [hm]; omega
  have h_step_hyp_12990 : 2 * (e ^ 2) ^ 2 ≤ Z := by omega
  have h_step_hyp_49224 : 32 * (e ^ 2) ^ 4 ≤ Z := by omega
  have h_le_hyp_6404 : 1024 ≤ Z := by omega
  have a : matrix_linear_eq_lem_60 de l e m E ((2 ^ (E + 2)) ^ (E + 1) ^ m) + 1024 ≤ Z ^ 5 := by
    rw [matrix_linear_eq_lem_60]
    generalize (2 ^ (E + 2)) ^ (E + 1) ^ m = P at wittSubspaceDef_942
    generalize (e ^ 2 + e ^ 2) ^ 2 = a₅ at h_le_hyp_2404
    generalize 2 * (e ^ 2) ^ 2 = a₆ at h_step_hyp_12990
    generalize 32 * (e ^ 2) ^ 4 = a₇ at h_step_hyp_49224
    generalize 2 ^ E = Q at matrixDef_170
    generalize E.factorial = F at IsMatrixLinearExistsPred640
    calc _ ≤ 2 * Z + (Z * (Z * Z * 2) + Z + 1) * (Z + 1) + 4 * (4 * Z) * (2 * (1 + (2 * Z + 2) ^ 2) + Z +
          2 * ((Z + Z) * Z) * (2 * Z) * 5) + Z * Z + 1024 := by gcongr
      _ ≤ _ := by
        linarith [Nat.mul_le_mul_right Z h_le_hyp_6404, Nat.mul_le_mul_right (Z ^ 2) h_le_hyp_6404, Nat.mul_le_mul_right (Z ^ 3) h_le_hyp_6404,
          Nat.mul_le_mul_right (Z ^ 4) h_le_hyp_6404]
  calc _ ≤ Z * (Z * (Z * Z ^ 5) ^ 1080) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul z₁ a) _))
    _ = Z ^ (6 * 1080 + 1 + 1) := by rw [← pow_succ', ← pow_mul, ← pow_succ', ← pow_succ']
    _ ≤ _ := by
      rw [IsConvexMeasureExistsPred82, ← pow_mul, pow_succ _ (m + 1)]
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))

theorem witt_subspace_le_of_mono_lem {y m x : ℕ} (h : m + 3 ≤ y) (hx : y + 1 ≤ x) : (2 ^ 2 ^ 2 ^ y + 1 + 2) ^ (m + 2) ≤ 2 ^ 2 ^ 2 ^ x := by
  have a : m + 3 ≤ 2 ^ 2 ^ y := h.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have b : 2 ^ 2 ^ y * 2 ^ 2 ^ y ≤ 2 ^ 2 ^ x := by
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hx)
  generalize 2 ^ 2 ^ y = S at a b
  have c : 2 ^ S + 1 + 2 ≤ 2 ^ (S + 1) := by
    have : S < 2 ^ S := Nat.lt_two_pow_self
    omega
  refine (Nat.pow_le_pow_left c _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (le_trans (by nlinarith) b)

theorem witt_subspace_le_lem_906 {de e m : ℕ} (he : 3 * e ≤ (16 * de) ^ 5) (hm : e ^ 2 + e ^ 2 = m + 3) (h₃ : 1 ≤ m) :
    10 ^ 4 * (m + 3) ^ 4 ≤ 10 ^ 15 * ((m * (m + 4) + 1) ^ 3 + 1) ^ 5 ∧
      10 ^ 15 * ((m * (m + 4) + 1) ^ 3 + 1) ^ 5 + 1 ≤ (16 * de) ^ 300 := by
  have a : m + 3 ≤ (m * (m + 4) + 1) ^ 3 + 1 :=
    (le_trans (by nlinarith) (Nat.le_self_pow three_ne_zero (m * (m + 4) + 1))).trans (Nat.le_succ _)
  have b : (m * (m + 4) + 1) ^ 3 + 1 ≤ ((m + 3) ^ 2) ^ 3 := Nat.pow_lt_pow_left (by nlinarith) three_ne_zero
  generalize (m * (m + 4) + 1) ^ 3 + 1 = w at a b
  refine ⟨Nat.mul_le_mul (by norm_num) ((Nat.pow_le_pow_left a 4).trans
    (Nat.pow_le_pow_right (by omega) (by norm_num))), ?_⟩
  have c := Nat.pow_le_pow_left b 5
  have c0 : 0 < w ^ 5 := pow_pos (by omega) _
  rw [← hm, show (((e ^ 2 + e ^ 2) ^ 2) ^ 3) ^ 5 = 2 ^ 30 * e ^ 60 by ring] at c
  have d := Nat.pow_le_pow_left he 60
  rw [← pow_mul, mul_pow] at d
  refine le_trans ?_ d
  generalize e ^ 60 = u at c
  generalize w ^ 5 = v at c c0
  omega

theorem core_arithmetic_le_lem_1650 {de : ℕ} (hde : 2 ≤ de) :
    3 * (de * (832 * ((2 * de + 2) * (de + 1)) * (4 * ((4 * de + 1) * (4 * de + 2))) + 4)) ≤ (16 * de) ^ 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  linarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4), Nat.zero_le (k ^ 5)]

end AbelianHeightsNs372
