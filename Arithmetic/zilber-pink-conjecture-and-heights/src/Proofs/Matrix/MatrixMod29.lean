import Proofs.Matrix.MatrixLinearMapIdeal
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.General.AuxDefs65
import Proofs.Matrix.MatrixIdealLocalRing7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
variable {g g' s s' : aux_sym_5046 n R} {w w' : auxDef_3015 l}
theorem aux_lem_4227 : localRingSubringFinsetDef :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 aux_lem_11768 (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).aut
end aux_sym_6671.aux_sym_5566
