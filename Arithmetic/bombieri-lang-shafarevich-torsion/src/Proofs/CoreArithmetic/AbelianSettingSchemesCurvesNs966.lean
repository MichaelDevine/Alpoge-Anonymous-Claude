import Proofs.CoreArithmetic.CoreArithmeticNs3088Power2
import Proofs.CoreArithmetic.CoreArithmeticNs2676CoreArithmeticLe
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2

namespace AbelianSetting

open Arithmetic2.V.EffectiveForm Arithmetic2.CoreArithmeticNs1306 CoreArithmeticNs2522

def SchemesCurvesNs966 : Prop := AbelianHeightsNs140 ∧ (IsAbelianHeightsExistsPred112 fun g d => _root_.ack 9 (g + d + 5)) ∧
  (IsIdealNormIdealLogExistsPred fun g d => _root_.ack 9 (g + d + 5)) ∧ IsAbelianHeightsExistsPred168 fun g d => _root_.ack 9 (g + d + 5)

theorem core_arithmetic_eq_lem_3732 (h : AbelianHeightsNs4.IsComputableEqPred) : SchemesCurvesNs966 := by
  obtain ⟨IsCombinatoricsGraphIffPred16, named, sizes, mono⟩ := h
  have good := CoreArithmeticNs3088.core_arithmetic_le_lem_1160
  have low := CoreArithmeticNs3088.core_arithmetic_le_lem_2706 4
  generalize CoreArithmeticNs3088.power_2 = K at good low
  obtain ⟨a, b, c, -⟩ := named (fun t n => jump K (n + t)) (fun t n => jump K (n + t)) (CoreArithmeticNs2676.matrix_linear_dvd_of_ideal_prime_lem good)
  have le (g d : ℕ) := ((sizes _ _).2 (jump K) good.jump (fun t n => (congrArg (jump K) (add_comm n t)).le)
    (fun t n => (congrArg (jump K) (add_comm n t)).le) g d).trans (low _)
  exact ⟨IsCombinatoricsGraphIffPred16, (mono _ _ le).1 a, (mono _ _ le).2.1 b, (mono _ _ le).2.2.1 c⟩

end AbelianSetting
