import Proofs.MatrixLinear.AbelianHeightsNs92MvpolyPolySupp
import Proofs.CoreArithmetic.VojtaEffectiveVojtaConst

namespace Corollaries.LogCotangent
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective

private theorem core_arithmetic_le_lem_2838 : CoreArithmeticNs3170 (baseBound E.constantZero blockSize) :=
  (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1

private theorem core_arithmetic_prop_lem_916 (i j k : ℕ) (h : i + j = k) :
    CoreArithmeticNs78 i (Arithmetic2.V.EffectiveForm.jump^[j] (baseBound E.constantZero blockSize)) (Arithmetic2.V.EffectiveForm.jump^[k] (baseBound E.constantZero blockSize)) :=
  ⟨core_arithmetic_le_lem_2838.abs_le_lem_2052 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

theorem core_arithmetic_eq_lem_18852 : AbelianHeightsNs92 := by
  have core_arithmetic_eq_lem_15176 : vojtaConst = Arithmetic2.V.EffectiveForm.jump^[7] (baseBound E.constantZero blockSize) := rfl
  have h_step_hyp_58940 : CoreArithmeticNs3170 vojtaConst := by rw [core_arithmetic_eq_lem_15176]; exact core_arithmetic_le_lem_2838.abs_le_lem_2052 7
  have hsize : PolynomialRingsNs10.CoreArithmeticNs134 vojtaConst := by rw [core_arithmetic_eq_lem_15176]; exact core_arithmetic_eq_lem_17696 _ _ (core_arithmetic_prop_lem_916 3 4 7 rfl)
  have hquot : IsSumLePred28 (Arithmetic2.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) :=
    finrank_lt_lem_22 _ _ (CoreArithmeticNs78.lift (i := 0) (core_arithmetic_prop_lem_916 1 5 6 rfl))
  have h_step_hyp_2558 : PolynomialRingsNs10.CoreArithmeticNs134 (Arithmetic2.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) := core_arithmetic_eq_lem_17696 _ _ (core_arithmetic_prop_lem_916 3 3 6 rfl)
  have hlift : Lift (Arithmetic2.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) vojtaConst :=
    by rw [core_arithmetic_eq_lem_15176]; exact CoreArithmeticNs78.lift (i := 0) (core_arithmetic_prop_lem_916 1 6 7 rfl)
  have log_height_finrank_le_lem_62 : Field.IsSumExistsPred92 vojtaConst := Field.abelian_heights_mem_lem_28 _ _ hlift h_step_hyp_2558 hquot
  have hlift' : Lift vojtaConst (Arithmetic2.V.EffectiveForm.jump vojtaConst) :=
    CoreArithmeticNs78.lift (i := 0) ⟨h_step_hyp_58940, fun b => by rw [zero_add, Function.iterate_one]⟩
  exact AbelianHeightsNs92.matrix_linear_prop_lem_1176 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400
    (CoreArithmeticNs3310.artin_galois_eq_lem_2486 _ _ hlift' hsize log_height_finrank_le_lem_62 core_arithmetic_eq_lem_15724)

end Corollaries.LogCotangent
