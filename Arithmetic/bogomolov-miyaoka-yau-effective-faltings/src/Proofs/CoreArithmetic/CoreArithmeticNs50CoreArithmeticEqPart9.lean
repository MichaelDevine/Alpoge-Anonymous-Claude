import Proofs.SchemesCurves.SchemesCurvesNs882IrredEqScheme
import Proofs.SchemesCurves.SchemesCurvesNs882SchemesCurvesExists

namespace Arithmetic2.CoreArithmeticNs50
open SchemesCurvesNs882

set_option linter.unusedVariables false in
theorem core_arithmetic_eq_lem_9784 (h : CoreArithmeticStruct122) : MatrixLinearNs88 := by
  intro F _ _
  refine ⟨fun ι _ ρ hρ => ?_, fun M => ⟨fun U A hU h hA h0 => schemes_curves_exists_lem_2 M hU hA h0, fun F' _ i M' h => ?_⟩⟩
  · obtain ⟨M, U, hU⟩ := core_arithmetic_exists_of_discr_finrank_lem ρ hρ
    refine ⟨M, U, hU, fun y => ?_⟩
    obtain ⟨W, hW⟩ := convex_measure_iff_lem_290 M y
    exact ⟨W, hW.1, fun j hj hA => hW.convex_measure_mem_lem_12 (hU j hj) hA⟩
  · obtain ⟨π, hπ, e⟩ := convex_measure_eq_lem_2872 M i M' h
    exact ⟨π, hπ, fun y => (schemes_curves_iff_lem_150 M i M' π y).2 e⟩

end Arithmetic2.CoreArithmeticNs50
