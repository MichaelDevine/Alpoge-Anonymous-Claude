import Proofs.MvPolynomial.MvpolyPolyMatrixLe30
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.General.Det8
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_6270
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (aux_sym_11009 auxDef_194 aux_sym_8415 aux_sym_816 AuxNs79 Int)
open aux_sym_10665 (auxDef_10560 aux_sym_364 AuxNs1402)
open aux_sym_10665.P (aux_sym_4150)
open N (AuxNs120 complexDef_122)
open Z.aux_sym_4567 (aux_lem_27576 aux_lem_24750 aux_lem_4067)
variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
variable (s' : auxDef_194 H) (s : auxDef_194 D) (b : aux_sym_8415 H D φ N X)
include s' s b
omit s' s b
variable (cn : auxDef_10560) (k : aux_sym_8323) (aux_sym_9570 : auxDef_4023) (red : auxDef_12687) (aux_sym_7538 : F.auxDef_3095) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (bp : aux_sym_10665.auxDef_6114) (sl : aux_sym_10665.complexEventuallyNhdsDef_4) (aux_sym_6249 : aux_sym_10665.aux_sym_4547)
  (fg : auxDef_7921) (aux_sym_6000 : AuxNs3950)
include cn k aux_sym_9570 red aux_sym_7538 h_step_5116 bp sl aux_sym_6249 fg aux_sym_6000
theorem aux_lem_5912 : AuxNs2601 := fun n => (aux_sym_6000 n).aux_lem_508 fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, aux_sym_1323, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := complex_ne_zero_of_matrix_lem_10 cn k aux_sym_9570 red aux_sym_7538 h_step_5116 bp sl aux_sym_6249 fg aux_sym_6000 D H φ N N s s' b
  exact ⟨q, j, q0, aux_sym_1323, aux_sym_4350, aux_sym_7167, fun M w f F => aux_sym_725 _ _ w f (dvd_mul_right 3 M) (t M) (aux_sym_7188.K.aux_lem_14267 F (dvd_mul_left _ _)), aux_sym_5151⟩
end aux_sym_6671.aux_sym_6529.aux_sym_6270
