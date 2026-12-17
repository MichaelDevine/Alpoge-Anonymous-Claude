import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation26
import Proofs.MvPolynomial.MvpolyPolyMatrix48

namespace aux_sym_5167.aux_sym_7962

def auxDef_11712 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[24] fun b => ack (4 * b + 21) (b + 5)

def computableDef_19 : Prop :=
  Computable auxDef_11712 ∧ ∀ g d : ℕ, d ≤ g → auxDef_9775 d g (1 / (g + 1)) (auxDef_11712 g)

end aux_sym_5167.aux_sym_7962
