import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients

namespace Arithmetic2.PointBounds.CoreArithmeticNs844
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open AbcStatement (tower)

private theorem mvpoly_poly_le_lem_260 (c n : ℕ) : c ^ n ≤ 2 ^ (c * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le n

private theorem core_arithmetic_le_lem_5882 (g : ℕ) :
    (g + 1 + g + 2) ^ (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) ≤
      tower 2 (2918 * (g + 12)) := by
  have hb : g + 1 + g + 2 ≤ (g + 12) ^ 2 := by nlinarith
  have he : (g + 1 + 11) ^ (2 * (9 ^ (2 + 1) + 9 ^ (2 + 1))) = (g + 12) ^ 2916 := by
    norm_num
  rw [he]
  calc (g + 1 + g + 2) ^ (g + 12) ^ 2916 ≤ 2 ^ ((g + 1 + g + 2) * (g + 12) ^ 2916) :=
        mvpoly_poly_le_lem_260 _ _
    _ ≤ 2 ^ ((g + 12) ^ 2918) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc (g + 1 + g + 2) * (g + 12) ^ 2916 ≤ (g + 12) ^ 2 * (g + 12) ^ 2916 :=
              Nat.mul_le_mul_right _ hb
          _ = (g + 12) ^ 2918 := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ ((g + 12) * 2918) :=
        Nat.pow_le_pow_right (by norm_num) (mvpoly_poly_le_lem_260 _ _)
    _ = tower 2 (2918 * (g + 12)) := by simp [tower, mul_comm]

private theorem core_arithmetic_le_lem_5722 (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => simpa [tower] using hxy
  | succ h ih => simpa [tower] using Nat.pow_le_pow_right (by norm_num) ih

private theorem core_arithmetic_le_lem_6472 {c Y : ℕ} (hc : c ≤ tower 2 Y) :
    c * tower 3 Y ≤ tower 3 (Y + 1) := by
  have h3 : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
  have h_eq_hyp_9622 : tower 3 (Y + 1) = 2 ^ 2 ^ 2 ^ (Y + 1) := by simp [tower]
  have h2 : tower 2 Y = 2 ^ 2 ^ Y := by simp [tower]
  rw [h3, h_eq_hyp_9622]
  calc c * 2 ^ tower 2 Y ≤ 2 ^ c * 2 ^ tower 2 Y :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le
    _ = 2 ^ (c + tower 2 Y) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (2 ^ Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ, ← h2]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (Y + 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.pow_le_pow_right (by norm_num)
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Y)
        omega

private theorem abs_le_of_supp_lem (g : ℕ) :
    10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5 ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2918 * (g + 12) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 ∧
      2 * (2 * g + 3) ≤ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      2 * 10 ^ 22 * (g + 1) ^ 60 + 1 ≤ 10 ^ 23 * (g + 1) ^ 60 := by
  have hu : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_4054 : g + 1 ≤ (g + 1) ^ 60 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 * (g + 1) ^ 4 + 1) ^ 3 + 1 ≤ 28 * ((g + 1) ^ 4) ^ 3 := by
    have : 2 * (g + 1) ^ 4 + 1 ≤ 3 * (g + 1) ^ 4 := by omega
    have h3 := Nat.pow_le_pow_left this 3
    have : 1 ≤ ((g + 1) ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow] at h3
    omega
  have h2 := Nat.pow_le_pow_left h1 5
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  norm_num at h2
  have hY : 2 * (2 * g + 3) ≤ 2 * 10 ^ 22 * (g + 1) ^ 60 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have a1 := Nat.lt_two_pow_self (n := 2 * 10 ^ 22 * (g + 1) ^ 60)
  have a2 := Nat.lt_two_pow_self (n := 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60))
  have : tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ 2 ^ (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp [tower]
  omega

private theorem core_arithmetic_le_lem_2398 {g m R e : ℕ} (hm : m ≤ g)
    (hR : R ≤ tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60))
    (he : e ≤ tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1) :
    2 * (m * e + (m + 2) * R) ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨-, -, hc, hY⟩ := abs_le_of_supp_lem g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have hgt : g + 1 ≤ tower 3 Y := by
    have : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
    have := Nat.lt_two_pow_self (n := tower 2 Y)
    omega
  have h1 : 2 * (m * e + (m + 2) * R) ≤ 2 * (2 * g + 3) * tower 3 Y := by
    have := Nat.mul_le_mul hm he
    have := Nat.mul_le_mul (show m + 2 ≤ g + 2 by omega) hR
    nlinarith
  exact h1.trans ((core_arithmetic_le_lem_6472 hc).trans (core_arithmetic_le_lem_5722 3 hY))

private theorem core_arithmetic_le_lem_4114 (prop_fld_480 : IsCoreArithmeticLePred296) (g : ℕ) : g ≤ (coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g ∧
    (coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g ≤ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) ∧
      (coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] ((coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g) ≤
        tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
  obtain ⟨h_le_hyp_5482, hclosed, h_eq_hyp_9320⟩ := prop_fld_480 (g + 1)
  obtain ⟨h_step_hyp_28920, -⟩ := h_eq_hyp_9320 (coreArithmeticDef_1626 (g + 1)) h_le_hyp_5482
  obtain ⟨-, hWY, -, -⟩ := abs_le_of_supp_lem g
  have val_fld_6544 : (coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] ((coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g) ≤
      tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    rw [← Function.iterate_add_apply]
    exact (hclosed _ g).trans ((core_arithmetic_le_lem_5882 g).trans (core_arithmetic_le_lem_5722 2 hWY))
  have h_step_hyp_2866 := h_step_hyp_28920 0 (9 ^ (2 + 1)) g g (Nat.zero_le _) le_rfl
  have hS2 := h_step_hyp_28920 0 (9 ^ (2 + 1)) ((coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g)
    ((coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g) (Nat.zero_le _) le_rfl
  rw [Function.iterate_zero_apply] at h_step_hyp_2866 hS2
  exact ⟨h_step_hyp_2866, hS2.trans val_fld_6544, val_fld_6544⟩

private theorem core_arithmetic_le_lem_5378 (g : ℕ) :
    tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤
        tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ∧
      tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨hXY, -, -, -⟩ := abs_le_of_supp_lem g
  set Y := 2 * 10 ^ 22 * (g + 1) ^ 60
  have h3 : tower 3 Y = 2 ^ tower 2 Y := by simp [tower]
  have h_lt_hyp_424 : tower 2 Y < tower 3 Y := by rw [h3]; exact Nat.lt_two_pow_self
  have h_le_hyp_11930 : tower 3 Y + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
    have := core_arithmetic_le_lem_2398 (g := g) (m := 0) (R := tower 3 Y) (e := 0) (Nat.zero_le _) le_rfl
      (Nat.zero_le _)
    have h1 : 1 ≤ tower 3 Y := by rw [h3]; exact Nat.one_le_two_pow
    omega
  exact ⟨by omega, Nat.add_le_add_right (core_arithmetic_le_lem_5722 3 hXY) 1, h_le_hyp_11930⟩
theorem core_arithmetic_le_lem_1114 (prop_fld_480 : IsCoreArithmeticLePred296) {g m : ℕ} (hm : m ≤ g) :
    g ≤ (coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g ∧
      (coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] ((coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g) ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1 ≤ tower 3 (10 ^ 23 * (g + 1) ^ 60) ∧
      ∀ R, R ≤ 2 ^ (coreArithmeticDef_1626 (g + 1))^[9 ^ (2 + 1)] g →
        2 * (m * (tower 3 (10 ^ 15 * ((2 * (g + 1) ^ 4 + 1) ^ 3 + 1) ^ 5) + 1) + (m + 2) * R) ≤
          tower 3 (10 ^ 23 * (g + 1) ^ 60) := by
  obtain ⟨h_step_hyp_2866, h_sum_eq_hyp_14, val_fld_6544⟩ := core_arithmetic_le_lem_4114 prop_fld_480 g
  obtain ⟨h_step_hyp_50432, h_exp_le_hyp_114, h_le_hyp_5804⟩ := core_arithmetic_le_lem_5378 g
  refine ⟨h_step_hyp_2866, val_fld_6544.trans (by omega), h_exp_le_hyp_114.trans h_le_hyp_5804, fun R hR => core_arithmetic_le_lem_2398 hm ?_ h_exp_le_hyp_114⟩
  have h3 : tower 3 (2 * 10 ^ 22 * (g + 1) ^ 60) = 2 ^ tower 2 (2 * 10 ^ 22 * (g + 1) ^ 60) := by
    simp only [tower]
  rw [h3]
  exact hR.trans (Nat.pow_le_pow_right (by norm_num) h_sum_eq_hyp_14)

end Arithmetic2.PointBounds.CoreArithmeticNs844
