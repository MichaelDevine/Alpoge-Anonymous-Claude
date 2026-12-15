import Proofs.CoreArithmetic.VojtaEffectiveVojtaConst
import Proofs.CoreArithmetic.CoreArithmeticNs1128CoreArithmeticEqPart3
import Proofs.CoreArithmetic.EffectiveFormComputableEq994

namespace Corollaries.CoreArithmeticNs1128
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

noncomputable def computableDef_30 : ℕ → ℕ := jump Arithmetic2.VojtaEffective.vojtaConst

theorem computable_eq_lem_534 : Computable computableDef_30 :=
  linear_recurrence_eq_lem_118 _ VojtaEffective.computable_eq_lem_632.1

theorem core_arithmetic_eq_lem_9540 : CoreArithmeticNs3170 Arithmetic2.VojtaEffective.vojtaConst := by
  have base := (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1
  have step : ∀ i, CoreArithmeticNs3170 (jump^[i] (baseBound E.constantZero blockSize)) := fun i => by
    induction i with
    | zero => exact base
    | succ i ih => rw [Function.iterate_succ_apply']; exact (core_arithmetic_eq_lem_4820 _ ih).2.2.1
  exact step 7

theorem core_arithmetic_eq_lem_14172 : IsWittSubspaceEqPred96 computableDef_30 := by
  have h_step_hyp_23636 : CoreArithmeticNs78 1 VojtaEffective.vojtaConst computableDef_30 :=
    ⟨core_arithmetic_eq_lem_9540, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩
  have frames : IsMvpolyPolyInfPlaceNeZeroPred4 VojtaEffective.vojtaConst fun g d => VojtaEffective.vojtaConst (g + d) := by
    have h := VojtaEffective.core_arithmetic_eq_lem_15724
    unfold wittSubspaceDef_390 at h
    exact h
  exact (core_arithmetic_eq_lem_21792 h_step_hyp_23636).1 frames

end Corollaries.CoreArithmeticNs1128
