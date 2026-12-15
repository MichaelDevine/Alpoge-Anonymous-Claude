import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2590
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart2

namespace Arithmetic2.CoreArithmeticNs2772
open Corollaries

def coreArithmeticDef_1810 (d n : ℕ) : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)

theorem core_arithmetic_eq_lem_23232 : szpiroFieldSharpConst coreArithmeticDef_1810 =
    fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  funext d m
  rw [szpiroFieldSharpConst, coreArithmeticDef_1810, szpiroIndex, add_assoc (36 * m)]

theorem core_arithmetic_eq_lem_4568 : abelianHeightsDef_710 coreArithmeticDef_1810 =
    fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  funext d m
  rw [abelianHeightsDef_710, coreArithmeticDef_1810, abelianHeightsDef_130, add_assoc (3 * m)]

theorem core_arithmetic_eq_lem_22906 (d t : ℕ) : AbcStatement.SharpInequalityAt d (1 / ((t : ℝ) + 1)) (coreArithmeticDef_1810 d t) := by
  rw [coreArithmeticDef_1810]
  exact FixedDegree.core_arithmetic_eq_lem_17860 d t

theorem core_arithmetic_eq_lem_10868 : ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C := fun C hC => by
  rw [hC, ← core_arithmetic_eq_lem_23232]
  exact ⟨(core_arithmetic_eq_lem_17478 _ core_arithmetic_eq_lem_22906).1, (core_arithmetic_eq_lem_17478 _ core_arithmetic_eq_lem_22906).2,
    (core_arithmetic_eq_lem_14964 _ core_arithmetic_eq_lem_22906).1⟩

theorem core_arithmetic_eq_lem_5986 :
    IsDiscrFinrankAbsNeZeroPred2 fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  rw [← core_arithmetic_eq_lem_4568]
  exact (core_arithmetic_eq_lem_14964 _ core_arithmetic_eq_lem_22906).2

end Arithmetic2.CoreArithmeticNs2772
