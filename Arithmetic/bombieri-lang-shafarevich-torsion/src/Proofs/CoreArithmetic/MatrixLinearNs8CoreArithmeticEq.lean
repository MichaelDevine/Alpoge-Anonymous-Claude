module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

universe u

theorem core_arithmetic_eq_lem_5770 : IsPolynomialRingsEqPred1288.{u} := by
  intro h_supp_mem_hyp_54 ι B _ _ _ C d _
  have : Module.Finite B (C.abs_exists_lem_108 0 d) := (h_supp_mem_hyp_54 ι B C 0 d).2
  have : Module.FinitePresentation B (C.IsMatrixLinearIffPred80 d) := Module.finitePresentation_of_finite _ _
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs8
