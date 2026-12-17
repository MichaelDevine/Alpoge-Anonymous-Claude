import Proofs.General.AuxDefs71
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix66
import Proofs.Matrix.MatrixComplexFilterLt
import Proofs.MvPolynomial.MvpolyMatrixFinrankIff2
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank16
import Proofs.IntermediateField.IntermediateFieldMvpolyComplex8

set_option autoImplicit false
namespace aux_sym_4729.F.AuxNs366
open AuxNs3604
variable (o : AuxNs372)
include o
theorem aux_decl_148 : auxDef_6795 := aux_sym_6671.aux_sym_122.M.aux_lem_7405 (aux_lem_24715 o) (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_29894 o) (aux_lem_25444 o)
theorem aux_decl_177 : complexDistDef_9 := aux_sym_6671.aux_sym_8411.M.aux_lem_6635 (aux_lem_5194 o) (aux_lem_27947 o) (aux_lem_28377 o) (aux_lem_10535 o) (aux_lem_25444 o) (aux_lem_13477 o) (aux_lem_23700 o)
  (aux_lem_30160 o) (aux_lem_29956 o) (aux_lem_18369 o) (aux_decl_148 o) (aux_lem_1500 o)
theorem aux_sym_152 : auxDef_13711 := AuxNs1994.aux_sym_6089 (aux_lem_24715 o) (aux_lem_21001 o) (aux_lem_14610 o)
theorem aux_sym_251 : schemeIntermediateFieldDef := aux_sym_6671.aux_sym_2902.aux_sym_6501.aux_lem_7996 (aux_sym_1984 o) (aux_lem_13487 o) (aux_lem_24715 o) (aux_lem_27947 o) (aux_lem_29894 o) (aux_lem_7316 o)
  (aux_lem_20496 o) (aux_decl_148 o) (aux_lem_16239 o) (aux_sym_152 o) (aux_lem_25444 o) (aux_lem_4920 o)
theorem aux_decl_371 : aux_sym_3620.aux_sym_8411.K.aux_sym_4831 := ⟨aux_sym_1890 o, aux_sym_1984 o, aux_lem_23700 o, aux_lem_30160 o, aux_lem_13487 o, aux_lem_29956 o, aux_lem_18369 o, aux_lem_28573 o, aux_lem_32332 o, aux_lem_18681 o, aux_lem_21482 o⟩
theorem aux_sym_53 : auxDef_9597 := aux_sym_288 (aux_decl_371 o) (aux_lem_24715 o) (aux_lem_29894 o) (aux_lem_25270 o) (aux_lem_14610 o) (aux_lem_16239 o) (aux_lem_20745 o)
  (aux_lem_24004 o) (aux_sym_6671.aux_sym_8411.M.aux_lem_26621 (aux_lem_5194 o) (aux_lem_7468 o) (aux_lem_27947 o) (aux_lem_25444 o) (aux_decl_148 o) (aux_decl_177 o))
theorem aux_decl_458 : auxDef_4269 := aux_sym_10149.aux_lem_10584 (aux_lem_19576 o) (aux_lem_10535 o) (aux_lem_26233 o) (aux_lem_14719 o) (aux_lem_11364 o) (aux_lem_25946 o)
  (aux_lem_26857 o)
theorem aux_sym_822 (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.aux_sym_7375 S := aux_lem_29248 o S (aux_lem_22618 o S) (aux_lem_19004 o S) (aux_lem_11005 o S)
theorem aux_decl_215 (aux_sym_5355 : auxDef_13442) : auxDef_122 := Nonempty.elim (aux_lem_9421 o) fun S =>
  aux_lem_11626 (aux_sym_53 o) (aux_sym_152 o) (aux_lem_1895 o) (aux_sym_251 o) (AuxNs1994.aux_lem_11233 (aux_lem_32349 o) (aux_decl_148 o)) (aux_decl_458 o) aux_sym_5355 (aux_sym_822 o S)
theorem aux_sym_5355 : auxDef_13442 := aux_sym_8571 (aux_lem_24715 o) (aux_lem_28796 o) (aux_lem_16239 o) (aux_lem_3175 o) (aux_lem_6879 o) (aux_lem_20745 o)
omit o in
theorem aux_sym_250 (h : GaloisNumberFieldNs65.AuxNs4553) : auxDef_122 := aux_decl_215 ⟨h.aux_sym_8275, h.ch⟩ (aux_sym_5355 ⟨h.aux_sym_8275, h.ch⟩)
end aux_sym_4729.F.AuxNs366
