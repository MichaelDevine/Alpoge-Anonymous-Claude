module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

universe u

theorem aux_lem_7451 : auxDef_10956.{u} := by
  intro h_step_31574 ι B _ _ _ C d _
  have : Module.Finite B (C.aux_sym_2433 0 d) := (h_step_31574 ι B C 0 d).2
  have : Module.FinitePresentation B (C.aux_sym_6678 d) := Module.finitePresentation_of_finite _ _
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

end aux_sym_5167.aux_sym_6953.AuxNs41
