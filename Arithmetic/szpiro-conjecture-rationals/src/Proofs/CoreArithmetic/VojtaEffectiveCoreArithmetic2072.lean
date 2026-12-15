import Proofs.CoreArithmetic.VojtaEffectiveVojtaConst
import Proofs.AbelianHeights.LangLogHeightFinrank
import Proofs.AbelianHeights.LangAbelianHeightsLe
import Proofs.AbelianHeights.LangWittSubspaceMvpolyPart2
import Proofs.AbelianHeights.LangWittSubspaceMvpoly
import Proofs.PolynomialRings.LangMvpolyPolySupp

namespace Arithmetic2.VojtaEffective

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

def coreArithmeticDef_2072 : ℕ → ℕ := jump vojtaConst

theorem core_arithmetic_eq_lem_9540 : CoreArithmeticNs3170 vojtaConst :=
  (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1.abs_le_lem_2052 7

theorem core_arithmetic_eq_lem_9708 : Lang.IsLogHeightFinrankLePred12 coreArithmeticDef_2072 (wittSubspaceDef_390 coreArithmeticDef_2072) := by
  have hH := (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1
  have hle : ∀ b, jump (jump^[3] (baseBound E.constantZero blockSize)) b ≤ vojtaConst b := by
    intro b
    rw [← Function.iterate_succ_apply' jump 3 (baseBound E.constantZero blockSize)]
    exact hH.core_arithmetic_le_lem_2706 4 3 b
  have hS : Lang.IsMvpolyPolyLogHeightExistsPred46 vojtaConst :=
    Lang.abelian_heights_prop_lem_536 core_arithmetic_eq_lem_17696 finrank_lt_lem_22 Field.artin_galois_mem_lem_264 Lang.mvpoly_poly_exists_lem_202
      Lang.artin_galois_eq_lem_434 hH vojtaConst hle
  have matrix_eq_zero_lem_168 : CoreArithmeticNs78 (0 + 1) vojtaConst coreArithmeticDef_2072 := by
    refine ⟨core_arithmetic_eq_lem_9540, fun b => ?_⟩
    rw [zero_add, Function.iterate_one]
    exact le_of_eq (by unfold coreArithmeticDef_2072; rfl)
  exact Lang.abelian_heights_eq_lem_2516 vojtaConst coreArithmeticDef_2072 (CoreArithmeticNs78.lift matrix_eq_zero_lem_168) hS core_arithmetic_eq_lem_4358

theorem core_arithmetic_eq_lem_25572 : AbcStatement.IsSumLePred70 :=
  Lang.polynomial_rings_eq_lem_304 _ _ core_arithmetic_eq_lem_9708

end Arithmetic2.VojtaEffective
