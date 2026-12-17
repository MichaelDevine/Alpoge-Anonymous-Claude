module

public import Proofs.Complex.ComplexMod13
public import Proofs.Calculus.ComplexDerivSumNeZero
public import Proofs.Norm.PrimeComplexNormNeZero

@[expose] public section

namespace aux_sym_9833.AuxNs1361

theorem aux_lem_28611 (hB : galoisNumberFieldDef) (h_step_2868 : RiemannHypothesis) :
    complexDef_65 := by
  intro N _ χ s hs h
  by_cases hχ : χ = 1
  · subst hχ
    exact complex_ne_zero_lem_56 h_step_2868 N hs (h.resolve_left fun h' => h' rfl)
  · exact ne_zero_of_complex_lem_40 hB hχ hs

end aux_sym_9833.AuxNs1361
