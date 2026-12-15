import Proofs.CoreArithmetic.AllDegreesMvpolyPolyCoeff
import Proofs.CoreArithmetic.CoreArithmeticNs6CoreArithmeticLe
import Proofs.CoreArithmetic.Bounded2CoreArithmetic1488

namespace Arithmetic2.IntegralPoints.AllDegrees
open AllDegreesForm AllDegreesForm.CoreArithmeticNs6 E E.CoreArithmeticNs3956 Module
open CoreArithmeticNs128 (core_arithmetic_le_lem_4556)
open TowerConstants (core_arithmetic_le_lem_1408)

theorem core_arithmetic_le_lem_3340 : polynomialRingsDef_530 2 ≤ 2 ^ 55 := by decide

theorem core_arithmetic_eq_lem_21154 {z k : ℕ} (hz : 20 ≤ z) (hk : Below 0 z 0 k) : Below 0 (z + 385) 0 (polynomialRingsDef_786 2 5 k) := by
  have c := @core_arithmetic_eq_lem_1576 0 z hz
  unfold polynomialRingsDef_786 wittSubspaceDef_166 TowerConstants.coreArithmeticDef_2768 polynomialRingsDef_60 polynomialRingsDef_330 polynomialRingsDef_912
  have a₂ : (5 * (6 * (3 * 5) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 47 := by norm_num
  have e : (4 * (6 * (3 * 5) ^ 2) + 14) * ((2 * (6 * (3 * 5) ^ 2) + 3) * (6 * (3 * 5) ^ 2) * 2) +
      10 * (6 * (3 * 5) ^ 2 + 2) ≤ 2 ^ 36 := by norm_num
  have hs := core_arithmetic_le_lem_3340
  generalize polynomialRingsDef_530 2 = s at hs
  generalize 6 * (3 * 5) ^ 2 = b at a₂ e
  have k' : Below 0 z 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : Below 0 (z + 56) 0 (MatrixLinearNs1664.coreArithmeticDef_2322 b b 2 (1000 * (8 * k ^ 2) ^ 8)) :=
    core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize MatrixLinearNs1664.coreArithmeticDef_2322 b b 2 (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @core_arithmetic_eq_lem_1576 0 (z + 56) (by omega)
  have h2 : Below 0 6 0 (2 * (5 * b ^ 2) ^ 2) := show _ ≤ 2 ^ 64 by omega
  have D := CoreArithmeticNs128.core_arithmetic_prop_lem_3454 (y := z + 56 + 6) (by omega) a₂ (by omega)
    (core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).core_arithmetic_prop_lem_1400
  have m := ((core_arithmetic_le_lem_4556 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((core_arithmetic_le_lem_4556 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 Q hs) (show _ ≤ z + 365 by omega)
  have u := @core_arithmetic_eq_lem_1576 0 (z + 365) (by omega) 1
  have A := core_arithmetic_le_lem_4556 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ z + 365 by omega)
  have A' := core_arithmetic_le_lem_4556 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ z + 365 by omega)
  exact core_arithmetic_le_lem_4556 ((A'.mul (((A.mul (((M.add u).mul (core_arithmetic_le_lem_4556 T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem cont_abs_le_of_closed_lem {k : ℕ} (hk : 2 ≤ k) : ∃ z, k ≤ 2 ^ 2 ^ z ∧ 2 ^ 2 ^ z ≤ k ^ 2 := by
  have ex : ∃ z, k ≤ 2 ^ 2 ^ z := ⟨k, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | z
  · exact hk.trans (Nat.le_self_pow two_ne_zero k)
  · rw [pow_succ 2 z, pow_mul]
    exact Nat.pow_le_pow_left (not_le.1 (Nat.find_min ex (by omega))).le 2

theorem matrix_linear_le_lem_1804 {k : ℕ} (hk : 2 ≤ k) : polynomialRingsDef_786 2 5 k ≤ k ^ 2 ^ 406 := by
  obtain ⟨z, h₁, h₂⟩ := cont_abs_le_of_closed_lem hk
  have h : polynomialRingsDef_786 2 5 k ≤ 2 ^ 2 ^ (z + 405) :=
    core_arithmetic_eq_lem_21154 (z := z + 20) (by omega) (core_arithmetic_le_lem_4556 (show Below 0 z 0 k from h₁) (by omega))
  rw [pow_add, pow_mul] at h
  rw [show 406 = 405 + 1 from rfl, pow_succ' 2, pow_mul]
  exact h.trans (Nat.pow_le_pow_left h₂ _)

theorem log_eq_lem_78 : MvpolyPolyCoeffStruct10 := fun k hk => ⟨_, matrix_linear_le_lem_1804 (by omega), fun F _ _ J matrix_eq_zero_lem_168 =>
  polynomial_rings_eq_lem_7316 Bounded2.coreArithmeticDef_1488 two_pos (by norm_num) F (Fin 5) (Fin 2) 1 k J (by simp) (by simp)
    (by norm_num) hk (le_trans (mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (add_le_add le_rfl
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) core_arithmetic_le_lem_3340))) (Nat.cast_nonneg _)) matrix_eq_zero_lem_168)⟩

end Arithmetic2.IntegralPoints.AllDegrees
