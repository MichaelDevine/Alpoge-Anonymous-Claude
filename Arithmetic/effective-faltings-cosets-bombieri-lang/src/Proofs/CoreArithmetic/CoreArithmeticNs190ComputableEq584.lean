import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart4
import Proofs.AbelianHeights.CoreArithmeticNs190LogCoprimeLt
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart6

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2 Arithmetic2.E Arithmetic2.WittSubspaceNs70

theorem computable_eq_lem_584 (hH : IsLogCoprimeLtPred) (hV : IsPrimeSpectrumIdealNormIdealIffPred) (hI : IsPrimeSpectrumIdealNormIdealEqPred) (hN : IsAbelianHeightsEqPred908) (hQ : IsAbelianHeightsLePred56) : IsCoreArithmeticLePred302 :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem core_arithmetic_prop_of_computable_lem_20 (hD : PrimeCardZmodStruct ConstantFamily.comparisonConstantDiagonal) (hP : IsPolynomialRingsLePred122 auxiliaryConstant) (h₁ : IsPolynomialRingsEqPred398) (h₂ : IsPolynomialRingsEqPred498) (h₃ : WittSubspaceNs908)
    (hO : IsCardLePred122 blockSize) (hF : IsFinrankLePred54 F.wittSubspaceDef_370) (hA : MvpolyPolyPrimeStruct16) (hc : IsCoreArithmeticEqPred2950)
    (wittDef_66 : IsCoreArithmeticEqPred1158) (xC : IsCoreArithmeticEqPred2856) (cm : Computable CoreArithmeticNs156.coreArithmeticDef_260) (coreArithmeticDef_926 : Computable CoreArithmeticNs156.coreArithmeticDef_2392)
    (hH : IsLogCoprimeLtPred) (hV : IsPrimeSpectrumIdealNormIdealIffPred) (hI : IsPrimeSpectrumIdealNormIdealEqPred) (hN : IsAbelianHeightsEqPred908) (hQ : IsAbelianHeightsLePred56) :
    AbcStatement.IsComputableExistsPred148 ∧ AbcStatement.IsComputableExistsPred136 ∧ AbcStatement.IsComputableExistsPred154 :=
  have h := core_arithmetic_prop_of_computable_lem_32 hD hP h₁ h₂ h₃ hO hF hA hc wittDef_66 xC (computable_eq_lem_276 core_arithmetic_eq_lem_10444 core_arithmetic_eq_lem_4956)
    (computable_eq_lem_868 core_arithmetic_eq_lem_10444 core_arithmetic_eq_lem_4956) cm coreArithmeticDef_926 (computable_eq_lem_584 hH hV hI hN hQ)
  ⟨h.1, h.2, polynomial_rings_eq_lem_1182 h.1⟩

end Arithmetic2.E.CoreArithmeticNs190
