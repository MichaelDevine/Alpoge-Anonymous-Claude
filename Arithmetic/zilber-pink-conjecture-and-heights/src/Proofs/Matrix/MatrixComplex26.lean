import Proofs.Matrix.MatrixSubmoduleIdealMem
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Prime.PrimeLt3
import Proofs.Matrix.MatrixMod30
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_8820
open aux_sym_7836 (AuxNs4060)
open aux_sym_5566.aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79)
open LT.A (aux_sym_5908)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {H : AuxNs4060 D.n l} {P : aux_sym_5046 D.n ℂ}
theorem aux_lem_8589 : auxDef_4482 :=
  fun w aux_sym_5355 aux_sym_10648 => aux_sym_4729.AuxNs5718.prime_lt_lem_3 (aux_lem_30626 w aux_sym_5355 aux_sym_10648) (aux_sym_4729.aux_sym_5566.aux_sym_2150 w)
end aux_sym_6671.aux_sym_6390.AuxNs4163
