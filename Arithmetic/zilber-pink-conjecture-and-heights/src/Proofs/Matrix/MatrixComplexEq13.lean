import Proofs.Matrix.MatrixComplex22
import Proofs.Matrix.MatrixDetComplexEq41

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.LT.AuxNs4376
open Matrix Complex aux_sym_9078

variable {g₁ r₁ g r : ℕ}

theorem aux_eq_lem_13227 (h4 : auxDef_11251) (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (hX : aux_sym_2836 s T ∈ aux_sym_10858 (g₁ + g) (r₁ + r)) :
    aux_sym_8744 (aux_sym_2836 s T) = aux_sym_5776 (aux_sym_8744 s) (aux_sym_8744 T) :=
  aux_eq_lem_12623 h4 ((aux_iff_lem_1123 s T).1 hX).1 ((aux_iff_lem_1123 s T).1 hX).2 hX

end aux_sym_2832.LT.AuxNs4376
