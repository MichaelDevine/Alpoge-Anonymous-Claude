import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65
import Proofs.Matrix.MatrixDetComplexEq27

open scoped ComplexOrder

namespace aux_sym_4033

theorem aux_lem_17208 : matrixDetLinIndepDef_8 := fun _ _ _ _ x => ⟨(Complex.nonneg_iff.1 (Matrix.posSemidef_gram ℂ x).det_nonneg).1,
  fun h => (Complex.pos_iff.1 (Matrix.posDef_gram_iff_linearIndependent.2 h).det_pos).1,
  fun g => (congrArg Complex.re (AuxNs459.aux_sym_113 x g)).trans (Complex.re_ofReal_mul _ _), fun _ h => (Complex.re_le_norm _).trans (AuxNs459.bound x h)⟩

end aux_sym_4033
