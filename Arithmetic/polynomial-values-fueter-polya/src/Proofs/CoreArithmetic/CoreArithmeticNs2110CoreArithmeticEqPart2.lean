module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

public section

namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

theorem core_arithmetic_eq_lem_144 : IsCoreArithmeticEqZeroPred := by
  intro d m x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄ h
  have hx : x₄ = x₁ + x₂ - x₃ := by rw [h]; abel
  subst hx
  simp only [coreArithmeticDef_812, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_comm x₂ x₁, dotProduct_comm x₃ x₁, dotProduct_comm x₃ x₂] at h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
