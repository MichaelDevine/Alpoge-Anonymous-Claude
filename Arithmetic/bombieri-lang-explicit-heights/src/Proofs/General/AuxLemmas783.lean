import Proofs.General.AuxLemmas232
import Proofs.Computability.Computable56
import Proofs.Computability.PrimeComputable2

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844

private theorem aux_lem_14079 : auxDef_13895 :=
  of_deriv_lem_2 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_7385 AuxNs5957.aux_lem_4631
    (AuxNs5957.aux_lem_4724 aux_lem_28606) AuxNs5957.aux_lem_31171 AuxNs6735.aux_lem_13244
    AuxNs6735.aux_lem_29021 AuxNs6735.aux_lem_24506 AuxNs6735.aux_lem_5423
    AuxNs296.aux_lem_28174 aux_lem_5177 aux_lem_30135 Field.aux_lem_1053 Field.aux_lem_20980
    Field.aux_lem_13489 Field.aux_lem_20331 Field.aux_lem_5934 Field.aux_lem_5308
    Field.aux_lem_8913 Field.aux_lem_23329 Field.aux_lem_7920 Field.aux_lem_10997
    Field.aux_lem_10259 Field.aux_lem_11801 Field.aux_lem_4586 Field.aux_lem_31731
    Field.aux_lem_5314 Field.aux_lem_23589 Field.aux_lem_21387

private theorem aux_lem_10605 : auxDef_12397 :=
  AuxNs279.aux_lem_25772 aux_lem_6251 AuxNs279.aux_decl_928 AuxNs279.aux_lem_24406

private theorem aux_lem_28975 : auxDef_4969 :=
  aux_lem_4506 AuxNs5957.aux_sym_1777 AuxNs5957.aux_lem_4631 AuxNs296.aux_lem_24686 AuxNs417.aux_lem_15452
    AuxNs6103.aux_lem_24285 AuxNs6103.aux_lem_6597 aux_lem_5177 aux_lem_30135 Field.aux_lem_5934
    Field.aux_lem_5308 aux_sym_8946.aux_lem_8846 aux_sym_8946.aux_lem_27007 aux_sym_8946.aux_lem_15168
    aux_sym_8946.aux_lem_2020 aux_sym_8946.aux_lem_31592 aux_sym_8946.aux_lem_28038 aux_sym_8946.aux_lem_26505 aux_sym_8946.aux_lem_20935
    aux_sym_8946.aux_lem_18290 aux_sym_8946.aux_lem_6249 aux_sym_8946.aux_lem_6767 aux_sym_8946.aux_lem_14534
    aux_sym_8946.aux_lem_8044 aux_sym_8946.aux_lem_18079 aux_sym_8946.aux_lem_12116 aux_sym_8946.aux_lem_17741

theorem aux_lem_21674 : auxDef_10162 := by
  intro G h₀ hc G' hG'
  have up : ∀ i j, AuxNs156 i G (aux_sym_1727^[i + j] G) := (aux_lem_6251 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, aux_sym_8606 (aux_sym_1727^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (aux_lem_6251 _ ih).2.2.1
  have mid : ∀ i j, AuxNs156 j (aux_sym_1727^[i] G) (aux_sym_1727^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : numberFieldMvpolyCardDef_4 (aux_sym_1727^[4] G) :=
    aux_lem_14079 _ _ (mid 3 1) (fun _ h => aux_sym_5167.AuxNs5844.aux_lem_22941 _ _ ⟨h₀, h⟩) fun _ h => AuxNs2937.aux_lem_18850 _ _ ⟨h₀, h⟩ hc
  have hn : numberFieldDef_146 (aux_sym_1727^[4] G) :=
    aux_lem_10882 _ _ ((aux_lem_6251 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  have top : AuxNs156 1 (aux_sym_1727^[6] G) G' :=
    ⟨good 6, fun b => by rw [← Function.iterate_add_apply]; exact hG' b⟩
  exact aux_lem_28975 _ _ top (fun _ h => aux_sym_5167.AuxNs5844.aux_lem_22941 _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => aux_lem_10605 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
