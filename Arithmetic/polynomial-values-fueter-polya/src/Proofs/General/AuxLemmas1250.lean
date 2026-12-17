module
public import Proofs.Complex.ComplexMod12

public section

namespace aux_sym_5167.AuxNs6785.aux_sym_5642

theorem aux_lem_302 : auxDef_28 := by
  intro d m x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄ h
  have hx : x₄ = x₁ + x₂ - x₃ := by rw [h]; abel
  subst hx
  simp only [aux_sym_3072, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_comm x₂ x₁, dotProduct_comm x₃ x₁, dotProduct_comm x₃ x₂] at h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end aux_sym_5167.AuxNs6785.aux_sym_5642
