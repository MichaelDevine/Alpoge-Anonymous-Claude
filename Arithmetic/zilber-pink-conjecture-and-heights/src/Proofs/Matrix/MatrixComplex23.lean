import Proofs.Matrix.MatrixFinsetCard15
import Proofs.Matrix.MatrixDetComplex77

set_option autoImplicit false
set_option exponentiation.threshold 999
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_4729.Y
theorem of_complex_lem_734 [aux_sym_703] {n : ℕ} {P Q : aux_sym_5046 n ℂ} (i : P * Q = 1) : aux_sym_6738 ((aux_sym_10453 n).aux_decl_400 (aux_sym_10453 P)) (aux_sym_10453 Q) (aux_sym_326 1) :=
  haveI := aux_lem_9920 (S := (aux_sym_10453 n).aux_decl_400 (aux_sym_10453 P)) (T := (aux_sym_10453 n).aux_decl_400 (aux_sym_10453 P)) (U := aux_sym_10453 Q) 9 fun R b h =>
    Matrix.inv_eq_right_inv i ▸ (AuxStruct4.aux_lem_24663 R n P b h.1 h.2).2
  inferInstance
end aux_sym_4729.AuxNs5718
