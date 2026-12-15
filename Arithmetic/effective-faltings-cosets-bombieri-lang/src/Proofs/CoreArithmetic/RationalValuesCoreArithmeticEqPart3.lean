module
public import Proofs.CoreArithmetic.RationalValuesCoreArithmeticEqPart2

@[expose] public section

namespace Arithmetic2.Deduction.RationalValues

theorem core_arithmetic_eq_lem_13832 : IsCoreArithmeticEqPred1504 := by
  intro h M _ _ _ O K₀ D hq hD z hz
  obtain ⟨Ξ, h_step_hyp_60028, hb⟩ := h M O hq K₀ z hz
  exact (O.valuation_le_one_iff _).1
    (hb False D fun g hg => ⟨(O.valuation_le_one_iff _).2 (hD g (h_step_hyp_60028 g hg)), False.elim⟩).1

end Arithmetic2.Deduction.RationalValues
