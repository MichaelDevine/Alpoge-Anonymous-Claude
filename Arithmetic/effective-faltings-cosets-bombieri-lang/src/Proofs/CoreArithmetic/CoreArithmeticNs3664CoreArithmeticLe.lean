module
public import Proofs.CoreArithmetic.CoreArithmeticNs3664CoreArithmetic1174

@[expose] public section

namespace Corollaries.CoreArithmeticNs3664

open AbcStatement Polynomial
open scoped Nat

private lemma core_arithmetic_le_lem_4234 {b d M k j : ℕ} (hb : b ≤ d + 1)
    (hM : 1 ≤ M) (hk : k ≤ d + 1) (hj : j ≤ d + 1) :
    2 * (b ^ k * M ^ j) ≤ coreArithmeticDef_1174 d M := by
  rw [coreArithmeticDef_1174, mul_pow]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hb k).trans (Nat.pow_le_pow_right (by omega) hk))
    (Nat.pow_le_pow_right hM hj))

private lemma core_arithmetic_le_lem_6834 {e n : ℕ} {K L Z r C F : ℝ} (hK : 0 ≤ K) (hL : 2 ≤ L)
    (IsConvexMeasureExistsPred82 : 1 ≤ Z) (hr₀ : 0 ≤ r) (hr : r ≤ L * Z ^ e) (hC₁ : 1 ≤ C) (hC : C ≤ L)
    (hF₀ : 0 ≤ F) (hF : C * F ≤ Z ^ (e + 2) + r)
    (hB : Z ^ (e + 2) ≤ K * (Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) :
    F ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
  have h_le_hyp_14048 : 0 < Z := one_pos.trans_le IsConvexMeasureExistsPred82
  have h_step_hyp_40824 : 0 ≤ Z * r * C * 4 ^ n := by positivity
  have hX : Z * r * C * 4 ^ n ≤ Z ^ (e + 1) * (L ^ 2 * 4 ^ n) :=
    calc Z * r * C * 4 ^ n ≤ Z * (L * Z ^ e) * L * 4 ^ n := by gcongr
      _ = Z ^ (e + 1) * (L ^ 2 * 4 ^ n) := by ring
  have deriv_coeff_nat_deg_le_lem_6 : ((Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) ^ (2 * (e + 2)) =
      (Z * r * C * 4 ^ n) ^ (2 * e + 5) := by
    rw [← Real.rpow_mul_natCast h_step_hyp_40824, ← Real.rpow_natCast _ (2 * e + 5)]
    congr 1
    push_cast
    field_simp
    ring
  have h₁ := pow_le_pow_left₀ (by positivity) hB (2 * (e + 2))
  rw [mul_pow, deriv_coeff_nat_deg_le_lem_6] at h₁
  have h₂ : Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) ≤
      Z ^ ((e + 1) * (2 * e + 5)) * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) :=
    calc Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) = (Z ^ (e + 2)) ^ (2 * (e + 2)) := by ring
      _ ≤ K ^ (2 * (e + 2)) * (Z * r * C * 4 ^ n) ^ (2 * e + 5) := h₁
      _ ≤ K ^ (2 * (e + 2)) * (Z ^ (e + 1) * (L ^ 2 * 4 ^ n)) ^ (2 * e + 5) := by gcongr
      _ = _ := by ring
  have h_diff_on_diff_hyp_30 : Z ^ (e + 2) ≤ K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5) :=
    (pow_le_pow_right₀ IsConvexMeasureExistsPred82 (Nat.le_succ _)).trans (le_of_mul_le_mul_left h₂ (by positivity))
  have h_step_hyp_56416 : Z ^ e ≤ Z ^ (e + 2) := pow_le_pow_right₀ IsConvexMeasureExistsPred82 (by omega)
  calc F ≤ C * F := le_mul_of_one_le_left hF₀ hC₁
    _ ≤ Z ^ (e + 2) + L * Z ^ (e + 2) := hF.trans (by gcongr; exact hr.trans (by gcongr))
    _ ≤ L ^ 2 * Z ^ (e + 2) := by
      have := mul_le_mul_of_nonneg_right (show 1 + L ≤ L ^ 2 by nlinarith) (pow_pos h_le_hyp_14048 (e + 2)).le
      linarith
    _ ≤ L ^ 2 * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) := by gcongr
    _ = K ^ (2 * (e + 2)) * L ^ (4 * e + 12) * 4 ^ (n * (2 * e + 5)) := by ring
    _ ≤ K ^ (2 * (e + 2)) * L ^ (9 * e + 18) * 4 ^ (n * (4 * e + 8)) := by
      gcongr <;> linarith
    _ = (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
      rw [← pow_mul, show (256 : ℝ) = 4 ^ 4 by norm_num, ← pow_mul]
      ring

theorem core_arithmetic_eq_lem_7204 : IsCoreArithmeticEqPred1752 := by
  intro hG hD hV e K hK P M hP hM x n hx
  obtain ⟨zmodDef_48, h_step_hyp_24144⟩ := hV P M (by omega) hM x
  rw [hP] at zmodDef_48
  rw [hx, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)] at zmodDef_48 h_step_hyp_24144
  refine ⟨?_, h_step_hyp_24144⟩
  have ha : P.coeff (e + 2) ≠ 0 := by
    rw [← hP, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hP
  have haM : |P.coeff (e + 2)| ≤ M := hM _
  have hM₁ : 1 ≤ M := by exact_mod_cast (Int.one_le_abs ha).trans haM
  obtain ⟨L, hL⟩ : ∃ L, L = coreArithmeticDef_1174 (e + 2) M := ⟨_, rfl⟩
  suffices n ≤ L ∨ n ≤ 3 * 256 ^ (e + 2) + Nat.log 2 ((K ^ 2 * L ^ 9) ^ (e + 2)) by
    rw [coreArithmeticDef_1060, ← hL]
    omega
  by_cases h_step_hyp_48178 : |x| ≤ M
  · left
    have h₁ : (n ! : ℤ) ≤ ((e + 3) ^ 1 * M ^ (e + 3) : ℕ) :=
      calc (n ! : ℤ) ≤ (↑(e + 2) + 1) * M * max 1 |x| ^ (e + 2) := zmodDef_48
        _ ≤ (↑(e + 2) + 1) * M * M ^ (e + 2) := by
          gcongr
          exact max_le (by exact_mod_cast hM₁) h_step_hyp_48178
        _ = _ := by push_cast; ring
    have h₂ := core_arithmetic_le_lem_4234 (b := e + 3) (d := e + 2) (k := 1)
      (j := e + 3) le_rfl hM₁ (by omega) le_rfl
    have h₃ : n ! ≤ (e + 3) ^ 1 * M ^ (e + 3) := by exact_mod_cast h₁
    have := Nat.self_le_factorial n
    omega
  rw [not_le] at h_step_hyp_48178
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at h_step_hyp_48178
    omega
  obtain ⟨c, h_step_hyp_13634⟩ : ∃ c : ℤ, c = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) :=
    ⟨_, rfl⟩
  obtain ⟨z, h_step_hyp_18292⟩ : ∃ z : ℤ, z = ((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1) :=
    ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    rw [h_step_hyp_13634]
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ ha)
  have prop_fld_2202 : 2 * c.natAbs ≤ L := by
    have : (P.coeff (e + 2)).natAbs ≤ M := by
      have : ((P.coeff (e + 2)).natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact haM
      exact_mod_cast this
    rw [hL, h_step_hyp_13634, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))).trans
      (core_arithmetic_le_lem_4234 (by omega) hM₁ (by omega) (by omega))
  have hsum : z ^ (e + 2) + (c * (n ! : ℤ) - z ^ (e + 2)) = c * (n ! : ℤ) := by ring
  by_cases hr : c * (n ! : ℤ) - z ^ (e + 2) = 0
  · left
    have := witt_subspace_lt_lem_118 c z (e + 2) n (by omega) hc (by linarith)
    omega
  right
  have hR : |c * (n ! : ℤ) - z ^ (e + 2)| ≤ L * |x| ^ e := by
    have := hD P e M hP hM x hx₀
    rwa [hx, ← h_step_hyp_13634, ← h_step_hyp_18292, ← hL] at this
  have hxz : |x| ≤ |z| := by
    have h₁ : 1 ≤ |P.coeff (e + 2)| := Int.one_le_abs ha
    have h₂ : |P.coeff (e + 1)| ≤ M := hM _
    have h₃ : (2 : ℤ) * |x| ≤ ((e + 2 : ℕ) : ℤ) * |P.coeff (e + 2)| * |x| := by
      gcongr
      push_cast
      nlinarith
    have h₄ := abs_sub_abs_le_abs_sub (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x) (-P.coeff (e + 1))
    rw [sub_neg_eq_add, abs_neg, ← h_step_hyp_18292, abs_mul, abs_mul, Nat.abs_cast] at h₄
    linarith
  have hz : z ≠ 0 := by
    rintro rfl
    exact hx₀ (abs_nonpos_iff.mp (hxz.trans_eq abs_zero))
  have hF : |c| * (n ! : ℤ) ≤ |z| ^ (e + 2) + |c * (n ! : ℤ) - z ^ (e + 2)| := by
    rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !), ← abs_mul, ← hsum, ← abs_pow,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)]
    exact abs_add_le _ _
  have h_eq_hyp_1162 : |c| ≤ L := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (by omega : c.natAbs ≤ L)
  have hL₂ : 2 ≤ L := by
    simpa [hL] using core_arithmetic_le_lem_4234 (b := 1) (d := e + 2) (k := 0)
      (j := 0) (by omega) hM₁ (by omega) (by omega)
  have hB := hK z _ c (e + 2) n (by omega) hz hr hc hsum
  have key := core_arithmetic_le_lem_6834 (F := (n ! : ℝ)) (L := (L : ℝ)) (by positivity)
    (by exact_mod_cast hL₂) (by exact_mod_cast Int.one_le_abs hz) (abs_nonneg _)
    (by exact_mod_cast hR.trans (by gcongr)) (by exact_mod_cast Int.one_le_abs hc)
    (by exact_mod_cast h_eq_hyp_1162) (by positivity) (by exact_mod_cast hF) hB
  have log_height_abs_le_lem : n ! ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * (256 ^ (e + 2)) ^ n := by exact_mod_cast key
  exact hG n _ _ (Nat.one_le_pow _ _ (by norm_num)) log_height_abs_le_lem

end Corollaries.CoreArithmeticNs3664
