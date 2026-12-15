module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

@[expose] public section

namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

theorem cases : IsConvexMeasureExistsPred := by
  intro d x₁ x₂ x₃ x₄ _
  by_cases h : x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨hu, core_arithmetic_eq_lem_15176, hw⟩ := h
  have hv' : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr core_arithmetic_eq_lem_15176
  have hw' : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr hw
  rcases le_total (coreArithmeticDef_812 (coreArithmeticDef_130 (x₁ - x₃))) (coreArithmeticDef_812 (coreArithmeticDef_130 (x₁ + x₂))) with h1 | h1 <;>
  rcases le_total (coreArithmeticDef_812 (coreArithmeticDef_130 (x₁ - x₄))) (coreArithmeticDef_812 (coreArithmeticDef_130 (x₁ + x₂))) with h2 | h2 <;>
  rcases le_total (coreArithmeticDef_812 (coreArithmeticDef_130 (x₁ - x₄))) (coreArithmeticDef_812 (coreArithmeticDef_130 (x₁ - x₃))) with h3 | h3 <;>
  first
    | exact Or.inl ⟨hu, hv', hw', by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨hv', hu, hw', by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨hw', hu, hv', by omega, by omega⟩)

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
