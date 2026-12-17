import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation43
import Proofs.Computability.PrimeComputable2

namespace AuxNs3019.AuxNs3294
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844

private theorem aux_lem_13720 : aux_sym_8606 (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) :=
  (aux_decl_698 E.aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367).1

private theorem aux_lem_7848 (i j k : ℕ) (h : i + j = k) :
    AuxNs156 i (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[k] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) :=
  ⟨aux_lem_13720.aux_sym_9103 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

theorem aux_sym_8142 : AuxNs1112 := by
  have aux_sym_6589 : vojtaConstInternal = aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) := rfl
  have h_step_52168 : aux_sym_8606 vojtaConstInternal := by rw [aux_sym_6589]; exact aux_lem_13720.aux_sym_9103 7
  have hsize : AuxNs32.AuxNs263 vojtaConstInternal := by rw [aux_sym_6589]; exact aux_lem_22941 _ _ (aux_lem_7848 3 4 7 rfl)
  have hquot : numberFieldSumDef_3 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) :=
    aux_lem_5177 _ _ (AuxNs156.lift (i := 0) (aux_lem_7848 1 5 6 rfl))
  have h_step_2209 : AuxNs32.AuxNs263 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) := aux_lem_22941 _ _ (aux_lem_7848 3 3 6 rfl)
  have hlift : Lift (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) vojtaConstInternal :=
    by rw [aux_sym_6589]; exact AuxNs156.lift (i := 0) (aux_lem_7848 1 6 7 rfl)
  have aux_sym_8683 : Field.numberFieldFinsetSumDef_3 vojtaConstInternal := Field.aux_lem_5308 _ _ hlift h_step_2209 hquot
  have hlift' : Lift vojtaConstInternal (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 vojtaConstInternal) :=
    AuxNs156.lift (i := 0) ⟨h_step_52168, fun b => by rw [zero_add, Function.iterate_one]⟩
  exact AuxNs1112.aux_lem_16141 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631
    (aux_sym_8946.aux_lem_8044 _ _ hlift' hsize aux_sym_8683 aux_lem_20317)

end AuxNs3019.AuxNs3294
