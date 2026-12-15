module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement

private theorem core_arithmetic_le_lem_2022 (A B : ℤ) :
    artin_galois_eq_lem_3504 A B ≤ max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (wittSubspaceDef_222 A B).natAbs :=
  le_max_of_le_left (max_le_max (Nat.le_mul_of_pos_left _ (by norm_num))
    (Nat.le_mul_of_pos_left _ (by norm_num)))

private theorem core_arithmetic_le_lem_1680 (A B : ℤ) :
    max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (wittSubspaceDef_222 A B).natAbs ≤
      31 * artin_galois_eq_lem_3504 A B := by
  have hA : A.natAbs ^ 3 ≤ artin_galois_eq_lem_3504 A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ artin_galois_eq_lem_3504 A B := le_max_right _ _
  have hD : (wittSubspaceDef_222 A B).natAbs ≤ 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by
    refine (Int.natAbs_add_le _ _).trans ?_
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem core_arithmetic_le_lem_5464 (A B : ℤ) :
    (A.natAbs * B.natAbs : ℝ) ≤ (artin_galois_eq_lem_3504 A B : ℝ) ^ ((5 : ℝ) / 6) := by
  have hA : (A.natAbs : ℝ) ^ 3 ≤ artin_galois_eq_lem_3504 A B := by exact_mod_cast le_max_left _ _
  have hB : (B.natAbs : ℝ) ^ 2 ≤ artin_galois_eq_lem_3504 A B := by exact_mod_cast le_max_right _ _
  have core_arithmetic_eq_lem_23628 : ((artin_galois_eq_lem_3504 A B : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (artin_galois_eq_lem_3504 A B : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  calc (A.natAbs * B.natAbs : ℝ) ^ 6 = ((A.natAbs : ℝ) ^ 3) ^ 2 * ((B.natAbs : ℝ) ^ 2) ^ 3 := by
        ring
    _ ≤ (artin_galois_eq_lem_3504 A B : ℝ) ^ 2 * (artin_galois_eq_lem_3504 A B : ℝ) ^ 3 := by gcongr
    _ = _ := by rw [core_arithmetic_eq_lem_23628]; ring

theorem core_arithmetic_eq_lem_12374 : IsCoreArithmeticEqPred1660 := by
  intro hT hR A B h_step_hyp_26672 hA hB hD
  obtain ⟨-, -, -, hg, -⟩ := hT A B hA hB hD
  have h_integral_hyp_2 := hR A B h_step_hyp_26672 hA hB hD
  set c := (IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2
  have hH : artin_galois_eq_lem_3504 A B ≤ c * convexMeasureDef_674 A B := hg ▸ core_arithmetic_le_lem_2022 A B
  have h_lt_hyp_1018 : 0 < convexMeasureDef_674 A B :=
    Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨?_, (Nat.le_mul_of_pos_right c h_lt_hyp_1018).trans (hg ▸ core_arithmetic_le_lem_1680 A B)⟩
  have log_height_abs_le_lem : naturalRadical ((IsConvexMeasureLtPred52 A B).1 * (IsConvexMeasureLtPred52 A B).2 * c) * IsProdLePred18 A B * artin_galois_eq_lem_3504 A B ≤
      abelianHeightsDef_430 * IsProdLePred24 A B * A.natAbs * B.natAbs * c := by
    refine (Nat.mul_le_mul_left _ hH).trans ?_
    rw [show ∀ x y z w : ℕ, x * y * (z * w) = x * w * y * z by intros; ring]
    exact Nat.mul_le_mul_right _ h_integral_hyp_2
  have hpos : (0 : ℝ) < artin_galois_eq_lem_3504 A B := by
    have : 0 < A.natAbs ^ 3 := by positivity
    exact_mod_cast this.trans_le (le_max_left _ _)
  rw [show -(1 : ℝ) / 6 = 5 / 6 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc _ ≤ (abelianHeightsDef_430 * IsProdLePred24 A B * A.natAbs * B.natAbs * c : ℝ) := by
        exact_mod_cast log_height_abs_le_lem
    _ = abelianHeightsDef_430 * IsProdLePred24 A B * c * (A.natAbs * B.natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_5464 A B) (by positivity)

end Corollaries.ConvexMeasureNs782
