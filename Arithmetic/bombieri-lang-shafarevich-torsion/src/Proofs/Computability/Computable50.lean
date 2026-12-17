import Proofs.Matrix.MatrixDetLinearMapEq12
import Proofs.Matrix.MatrixDetTraceEq2
import Proofs.Matrix.MatrixSubmoduleAlgHomExists
import Proofs.Polynomial.PolyMatrixDetEq7
import Proofs.Matrix.MatrixDetTrace8
import Proofs.NumberField.NumberFieldPadicMatrix
import Proofs.NumberField.NumberFieldMatrixRingHom3
import Proofs.NumberField.NumberFieldMatrixLinearMap7
import Proofs.NumberField.NumberFieldMatrixDetLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank13
import Proofs.Matrix.MatrixDetTraceEq15
import Proofs.NumberField.NumberFieldFinrankLogExists

namespace AuxNs4304

variable {β : ℕ → ℕ}

theorem AuxNs3176.of_computable_lem_2 (h : AuxNs3176 β) (hβ : Computable β) : computableDef_25 β :=
  of_computable_lem_34 hβ aux_lem_28313 aux_lem_27006 (of_computable_lem_27 hβ h) (aux_lem_27443 aux_lem_15402)

theorem AuxNs3176.aux_sym_4143 (h : AuxNs3176 β) (hβ : Computable β) : computableDef_171 β :=
  of_computable_lem_65 hβ aux_sym_3458 aux_sym_10552 h

theorem AuxNs3176.of_computable_lem_60 (h : AuxNs3176 β) (hβ : Computable β) : computableDef_187 β :=
  of_computable_lem_22 hβ aux_lem_23764 aux_lem_28313 (h.of_computable_lem_2 hβ) (of_computable_lem_47 hβ (h.aux_sym_4143 hβ))
    aux_lem_7448

theorem aux_lem_6075 (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) : computableDef_163 :=
  have ⟨_, _, h, level⟩ := aux_exists_lem_469 h
  aux_lem_6718 fun b => (aux_lem_10568 h level b).of_computable_lem_60 (.const b)

theorem aux_lem_4808 (h : AuxNs2565.computableDef_110) : computableDef_37 :=
  aux_lem_4317 ((aux_lem_3599 h).of_computable_lem_60 .id)

end AuxNs4304
