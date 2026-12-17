module
public import Proofs.Complex.ComplexMod12

@[expose] public section

namespace aux_sym_5167.AuxNs6785.aux_sym_5642

theorem cases : auxDef_67 := by
  intro d x₁ x₂ x₃ x₄ _
  by_cases h : x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨hu, aux_sym_6589, hw⟩ := h
  have hv' : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr aux_sym_6589
  have hw' : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr hw
  rcases le_total (aux_sym_3072 (aux_sym_497 (x₁ - x₃))) (aux_sym_3072 (aux_sym_497 (x₁ + x₂))) with h1 | h1 <;>
  rcases le_total (aux_sym_3072 (aux_sym_497 (x₁ - x₄))) (aux_sym_3072 (aux_sym_497 (x₁ + x₂))) with h2 | h2 <;>
  rcases le_total (aux_sym_3072 (aux_sym_497 (x₁ - x₄))) (aux_sym_3072 (aux_sym_497 (x₁ - x₃))) with h3 | h3 <;>
  first
    | exact Or.inl ⟨hu, hv', hw', by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨hv', hu, hw', by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨hw', hu, hv', by omega, by omega⟩)

end aux_sym_5167.AuxNs6785.aux_sym_5642
