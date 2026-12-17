module

public import Proofs.Complex.ComplexEq5
public import Proofs.Norm.PrimeComplexNormEqZero2
public import Proofs.Norm.PrimeComplexNormNeZero

@[expose] public section

namespace aux_sym_9833.AuxNs1361

theorem aux_lem_19951 (hH : complexDef_65) (h_step_2868 : RiemannHypothesis) :
    complexDef_12 := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hz' : χ.primitiveCharacter.LFunction s = 0 :=
    eq_zero_of_complex_lem_29 χ h0 hs1 hz
  by_cases hc : χ.conductor = 1
  · have aux_sym_3753 : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [aux_sym_3753] at hz'
    exact eq_of_complex_lem_1081 h_step_2868 χ.conductor h0 h1 hz'
  · exact eq_of_complex_lem_1044 hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end aux_sym_9833.AuxNs1361
