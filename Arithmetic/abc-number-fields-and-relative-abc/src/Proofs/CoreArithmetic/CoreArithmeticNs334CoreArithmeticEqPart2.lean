import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs4002CoreArithmeticLePart2

open scoped NNReal BigOperators
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem core_arithmetic_eq_lem_23616 : IsCoreArithmeticEqPred2912 := by
  intro _hV h_step_hyp_16226 h_step_hyp_23996 hF
  obtain ⟨-, -, -, -, cardDef_78, -, h_step_hyp_11990, -, h_step_hyp_50372⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs primeSpectrumIdealPrimeDef
  obtain ⟨core_arithmetic_exists_lem_758, core_arithmetic_eq_lem_17526⟩ := hk
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := by
    have h1 := hB.prop_fld_270.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact CoreArithmeticNs4002.matrix_linear_prop_of_matrix_lem F S b C J t t a e p m s hN hB matrix_linear_exists_lem_1318 le_rfl ha core_arithmetic_exists_lem_758 core_arithmetic_eq_lem_17526 hH hρ hD primeSpectrumIdealPrimeDef
    (h_step_hyp_50372 n S.κ _ _ S.prop_fld_2326 hI).2
    (cardDef_78 F S s hy hs).2.2.2
    (fun T hT hp => (h_step_hyp_11990 F S s a e p m T hn hαγ hL hy hR hI core_arithmetic_exists_lem_758 hp hs hT).1)

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs334
