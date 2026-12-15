import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart123
import Proofs.CoreArithmetic.CorollariesCoreArithmetic806
import Proofs.CoreArithmetic.ExplicitConstantsFormIntegerConstant

namespace Arithmetic2.CoreArithmeticNs202.PolynomialRingsNs22

open AbcStatement Corollaries Corollaries.ConductorCount  Real

theorem abelian_heights_eq_lem_1106 : IsAbsNeZeroPred70 :=
  core_arithmetic_prop_lem_806 core_arithmetic_eq_lem_3914 core_arithmetic_eq_lem_4808

theorem abs_ne_zero_lem_136 : IsWittSubspaceExistsPred228 :=
  core_arithmetic_prop_lem_1420 core_arithmetic_eq_lem_3914 core_arithmetic_eq_lem_1340

theorem abelian_heights_le_of_abs_lem_2 (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (B : ℝ) (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic2.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor_2 (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ faltingsHeightInt W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine abelian_heights_eq_lem_1106 _ _ (by positivity) ?_ ?_ (Arithmetic2.ExplicitConstantsForm.core_arithmetic_eq_lem_4678 (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ tower 2 (12 * (n + 5) + 90))

end Arithmetic2.CoreArithmeticNs202.PolynomialRingsNs22
