import Proofs.CoreArithmetic.FlatSlopeTwoExplicit
import Proofs.CoreArithmetic.FlatCoreArithmeticLe
import Proofs.CoreArithmetic.OneWittSubspaceNs1034
import Proofs.CoreArithmetic.Bounded2InequalityFixedDegree

namespace Arithmetic2.Flat.One
open E.CoreArithmeticNs3956 Arithmetic2.AllDegreesForm.CoreArithmeticNs6 WittSubspaceNs82 WittSubspaceNs82.CoreArithmeticNs156
open CoreArithmeticNs128 (core_arithmetic_le_lem_4556)
open TowerConstants (core_arithmetic_le_lem_1408)

def IsCoeffLePred8 (t : ℕ) : ℕ :=
  wittSubspaceDef_1022 (coreArithmeticDef_1014 (order (t + 1)) (7 * count_2 (t + 1))) (degree_2 (t + 1)) + wittSubspaceDef_136 t

theorem core_arithmetic_le_of_coeff_lem (coeff : CoreArithmeticNs3560) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    polynomialRingsDef_530 (order (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ Below 0 (36 * l + 754) 10 (IsCoeffLePred8 t) := by
  have sum_eq_lem_1098 : wittSubspaceDef_768 3 = 61 := rfl
  have el : wittSubspaceDef_312 61 3 (t + 1) = l := by rw [wittSubspaceDef_312, ← hl]; ring
  have hr₂ : 2 * wittSubspaceDef_336 3 (t + 1) ≤ l := by rw [wittSubspaceDef_336]; omega
  have hy : 20 ≤ l := by omega
  have D : Below 0 (36 * l + 754) 0 (wittSubspaceDef_136 t) :=
    core_arithmetic_le_lem_2822 ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [IsCoeffLePred8, wittSubspaceDef_1022, count_2, degree_2, order, computable_eq_lem_26, IsConvexMeasureLePred64, sum_eq_lem_1098, el]
  clear hl el
  generalize wittSubspaceDef_336 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @core_arithmetic_eq_lem_1576 0 l hy
  have n₁ := @core_arithmetic_eq_lem_1576 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, Below 0 l c x → c ≤ 60 → Below 0 (2 * l + 60) 0 x := fun h hc => core_arithmetic_le_lem_4556 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : Below 0 l 0 l := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have R : Below 0 l 0 r := L.core_arithmetic_le_lem_78 hr
  have m0 : 2 * wittSubspaceDef_748 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [wittSubspaceDef_748, wittSubspaceDef_62, pow_succ]
    omega
  have M : Below 0 l 11 (wittSubspaceDef_748 3 l + 1) := (core_arithmetic_le_lem_2822 (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * wittSubspaceDef_748 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : Below 0 (2 * l + 60) 0 (mvpolyPolyDef_960 3 l) := core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408
    ((((n₀ 2).mul (T.mul (L.add (n₀ (wittSubspaceDef_688 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : Below 0 l 22 (wittSubspaceDef_902 61 l (wittSubspaceDef_748 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : Below 0 (2 * l + 60) 20 (wittSubspaceDef_548 (20 * r ^ 2 * wittSubspaceDef_902 61 l (wittSubspaceDef_748 3 l) + mvpolyPolyDef_960 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : wittSubspaceDef_748 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (wittSubspaceDef_748 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := core_arithmetic_le_lem_4556 (core_arithmetic_prop_lem_3190 (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((core_arithmetic_le_lem_4556 Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @core_arithmetic_eq_lem_1576 0 (36 * l + 754) (by omega)
  exact ⟨(core_arithmetic_le_lem_5150 (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (core_arithmetic_le_lem_4556 Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

theorem core_arithmetic_prop_of_coeff_lem (coeff : CoreArithmeticNs3560)
    (h : SlopeOneWith wittSubspaceDef_136 IsCoeffLePred8 fun t => polynomialRingsDef_530 (order (t + 1))) : SlopeOneExplicit := by
  intro t F _ _ x h₀ h₁
  obtain ⟨e, c⟩ := core_arithmetic_le_of_coeff_lem coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have matrix_linear_eq_lem_10600 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  have c' : IsCoeffLePred8 t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) matrix_linear_eq_lem_10600))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

theorem core_arithmetic_le_lem_2178 (h : SlopeOneExplicit) : AllDegreesForm.Bounded2.InequalityFixedDegree := fun t F _ _ x h₀ h₁ => by
  have le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (le_trans (by omega) Nat.lt_two_pow_self.le)
  refine (h t F x h₀ h₁).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (div_nonneg
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)))) le_rfl

end Arithmetic2.Flat.One
