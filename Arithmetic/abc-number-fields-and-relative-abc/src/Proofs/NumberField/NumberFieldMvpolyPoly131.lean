import Proofs.WittVector.WittNumberFieldPoly5
import Proofs.MvPolynomial.Mvpoly46

namespace aux_sym_5167.AuxNs3704
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
noncomputable def mvpolyCoeffSumDef (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, aux_sym_4157.ht (P.coeff m)
end

end aux_sym_5167.AuxNs3704
