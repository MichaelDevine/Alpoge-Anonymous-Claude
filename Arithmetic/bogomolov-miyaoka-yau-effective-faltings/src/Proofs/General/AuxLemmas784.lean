import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
import Proofs.Computability.ComputableEq3
import Proofs.General.AuxLemmas823
import Proofs.NumberField.NumberFieldMvpolyFinrankLe16
import Proofs.NumberField.NumberFieldMvpolyFinset14
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation54

namespace AuxNs3019.AuxNs3294
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 aux_sym_5167.AuxNs2305.AuxNs4389

private theorem aux_lem_13720 : aux_sym_8606 (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) :=
  (aux_decl_698 E.aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367).1

private theorem aux_lem_7848 (i j k : ℕ) (h : i + j = k) :
    AuxNs156 i (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[k] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) :=
  ⟨aux_lem_13720.aux_sym_9103 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

private theorem aux_lem_20715 {G' : ℕ → ℕ} (h : ∀ b, aux_sym_5167.V.aux_sym_7037.aux_sym_1727 vojtaConstInternal b ≤ G' b) : Lift vojtaConstInternal G' :=
  have aux_sym_5952 : Lift vojtaConstInternal (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 vojtaConstInternal) :=
    AuxNs156.lift (i := 0) ⟨aux_lem_12342, fun b => by rw [zero_add, Function.iterate_one]⟩
  ⟨aux_lem_12342, fun b => (aux_sym_5952.2 b).trans (h b)⟩

theorem aux_lem_24776 : AuxNs5983 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 vojtaConstInternal) AuxNs210 := by
  intro G' h
  have aux_sym_6589 : vojtaConstInternal = aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) := rfl
  have hle : ∀ b, vojtaConstInternal b ≤ G' b := fun b => (aux_lem_12342.aux_sym_5424 b).trans (h b)
  have hL := aux_lem_20715 h
  have hsize : AuxNs32.AuxNs263 vojtaConstInternal := aux_lem_9707 _ fun _ => le_rfl
  have h_step_2209 : AuxNs32.AuxNs263 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) := aux_lem_22941 _ _ (aux_lem_7848 3 3 6 rfl)
  have h_step_17046 : numberFieldSumDef_3 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) :=
    aux_lem_5177 _ _ (AuxNs156.lift (i := 0) (aux_lem_7848 1 5 6 rfl))
  have h_step_5443 : Lift (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) vojtaConstInternal := by
    rw [aux_sym_6589]; exact AuxNs156.lift (i := 0) (aux_lem_7848 1 6 7 rfl)
  have hquot : numberFieldSumDef_3 vojtaConstInternal := aux_lem_5177 _ _ h_step_5443
  have aux_sym_8683 : Field.numberFieldFinsetSumDef_3 vojtaConstInternal := Field.aux_lem_5308 _ _ h_step_5443 h_step_2209 h_step_17046
  have aux_sym_5102 : AuxNs5666.AuxNs1919 vojtaConstInternal := AuxNs5666.aux_sym_7185 _ _ h_step_5443 h_step_17046
  have h_step_16316 : Field.aevalDef_24 vojtaConstInternal := aux_lem_32722 _ fun _ => le_rfl
  exact ⟨aux_lem_9707 G' hle, Field.aux_lem_20980, aux_lem_32722 G' hle,
    aux_lem_15552 G' hle, Field.aux_lem_5308 _ _ hL hsize hquot, aux_lem_5177 _ _ hL,
    AuxNs5666.aux_sym_7185 _ _ hL hquot, AuxNs5666.aux_lem_1539 _ _ hL hsize h_step_16316 aux_sym_5102,
    aux_sym_8946.aux_lem_8044 _ _ hL hsize aux_sym_8683 aux_lem_20317⟩

theorem aux_lem_32526 {i j : ℕ} (hij : i < j) :
    AuxNs156 1 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] vojtaConstInternal) (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) := by
  refine ⟨aux_lem_12342.aux_sym_9103 i, fun b => ?_⟩
  rw [Function.iterate_one, ← Function.iterate_succ_apply' aux_sym_5167.V.aux_sym_7037.aux_sym_1727 i vojtaConstInternal]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact aux_lem_12342.aux_sym_4452 (i + 1) d b

end AuxNs3019.AuxNs3294
