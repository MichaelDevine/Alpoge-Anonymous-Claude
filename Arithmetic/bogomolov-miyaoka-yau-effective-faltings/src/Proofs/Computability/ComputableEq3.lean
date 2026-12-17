import Proofs.General.AuxLemmas890
import Proofs.General.AuxLemmas823

namespace aux_sym_5167.AuxNs2305.AuxNs4389

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs4389

private theorem aux_eq_lem_5050 (m n : ℕ) (H : ℕ → ℕ) (b : ℕ) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[m] (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[n] H) b = aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[m + n] H b :=
  congrFun (Function.iterate_add_apply aux_sym_5167.V.aux_sym_7037.aux_sym_1727 m n H).symm b

private theorem aux_lem_13720 : aux_sym_8606 (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) :=
  (aux_decl_698 E.aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367).1

private theorem aux_lem_27230 {n : ℕ} (G' : ℕ → ℕ) (h : ∀ b, aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[3 + n] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) b ≤ G' b) :
    AuxNs32.AuxNs263 G' :=
  aux_lem_22941 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[n] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) G' ⟨aux_lem_13720.aux_sym_9103 n, fun b => (aux_eq_lem_5050 3 n _ b).trans_le (h b)⟩

theorem aux_lem_9707 : AuxNs5983 vojtaConstInternal AuxNs32.AuxNs263 :=
  fun G' h => aux_lem_27230 (n := 4) G' h

private theorem aux_lem_13458 (G' : ℕ → ℕ) (h : ∀ b, vojtaConstInternal b ≤ G' b) :
    Lift (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[6] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) G' :=
  AuxNs156.lift (i := 0) ⟨aux_lem_13720.aux_sym_9103 6, fun b => (aux_eq_lem_5050 (0 + 1) 6 _ b).trans_le (h b)⟩

theorem aux_lem_32722 : AuxNs5983 vojtaConstInternal Field.aevalDef_24 :=
  fun G' h => Field.aux_lem_5934 _ G' (aux_lem_13458 G' h) (aux_lem_27230 (n := 3) _ fun b => le_of_eq rfl)

theorem aux_lem_15552 : AuxNs5983 vojtaConstInternal Field.finsetDef_420 :=
  fun G' h => Field.aux_lem_31731 _ G' (aux_lem_13458 G' h) (aux_lem_27230 (n := 3) _ fun b => le_of_eq rfl)

theorem aux_lem_1804 : AuxNs156 4 vojtaConstInternal (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal) :=
  ⟨aux_lem_12342, fun _ => le_rfl⟩

theorem aux_lem_3937 :
    numberFieldMvpolyFinrankDef_35 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal) (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal)) :=
  aux_lem_15904 aux_lem_1804 aux_lem_9707 Field.aux_lem_1053
    Field.aux_lem_20980 (Field.aux_lem_20331 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631)
    aux_lem_32722 aux_lem_15552 aux_sym_5167.AuxNs5844.aux_lem_20317

theorem aux_lem_7357 : numberFieldMvpolyFinrankDef_12 (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal)) :=
  aux_lem_4044 (G' := aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal) aux_lem_1804 aux_lem_9707
    Field.aux_lem_20980 aux_sym_5167.AuxNs5844.aux_lem_20317

theorem computable_lem_172 :
    Computable (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal) ∧ Computable₂ (auxDef_4561 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[4] vojtaConstInternal)) :=
  ⟨computable_lem_488 aux_sym_1529 aux_sym_5167.AuxNs5844.computable_lem_407.1 4,
    computable_lem_423 (computable_lem_488 aux_sym_1529 aux_sym_5167.AuxNs5844.computable_lem_407.1 4)⟩

theorem aux_lem_8230 : numberFieldMvpolyFinrankDef_73 :=
  aux_lem_9573 _ _ aux_lem_3937

theorem aux_lem_13265 : numberFieldMvpolyFinrankDef_85 :=
  aux_lem_7876 _ aux_lem_7357

end aux_sym_5167.AuxNs2305.AuxNs4389
