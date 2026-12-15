import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart4
import Proofs.CoreArithmetic.SmoothCurveAbs102
import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticEqPart12

namespace Arithmetic2.SmoothCurve

theorem core_arithmetic_eq_lem_10586 : IsCoreArithmeticLtPred32 := CoreArithmeticNs50.core_arithmetic_eq_lem_1106 CoreArithmeticNs50.core_arithmetic_eq_lem_20962

theorem abs_lt_lem_76 : IsCoreArithmeticLePred164 := core_arithmetic_eq_lem_16326 core_arithmetic_eq_lem_11656 core_arithmetic_eq_lem_10586

theorem abs_prop_lem_66 (F : Type) [Field F] [NumberField F] (P : Pair F) (hyp : 2 < 2 * P.C.genus + P.degree_2) :
    IsGLB {h | P.PolyFinrankProdStruct h} (absDef_102 F P) := by
  obtain ⟨N, Φ, hΦ⟩ := matrix_exists_of_lin_indep_lem _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_11656 _ _ hyp (Φ i).toAbelianHeightsNs544 _ _ _ _ _ (Φ i).core_arithmetic_eq_lem_17060 (Φ i).pos (Φ i).presentation
  obtain ⟨c', hc'⟩ := core_arithmetic_eq_lem_10586 _ _ hyp (Φ i).toAbelianHeightsNs544 _ _ _ _ _ (Φ i).core_arithmetic_eq_lem_17060 (Φ i).pos (Φ i).presentation
  exact isGLB_csInf ⟨_, hc' F P w rfl hw⟩ ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩

end Arithmetic2.SmoothCurve
