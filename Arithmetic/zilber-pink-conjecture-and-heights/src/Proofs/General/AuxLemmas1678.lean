import Proofs.General.AuxLemmas1510
import Proofs.General.AuxDefs58

set_option autoImplicit false
namespace AuxNs813

theorem aux_decl_410 : aux_sym_6671.AuxNs165.aux_sym_6649 :=
  have o : AuxNs372 := ⟨⟩
  ⟨aux_lem_18369 o, aux_lem_23700 o, aux_lem_30160 o, aux_lem_29956 o, aux_lem_13487 o, aux_lem_28573 o, aux_lem_32332 o, aux_lem_32439 o, aux_lem_18681 o,
    aux_lem_32324 o, aux_sym_1890 o, aux_sym_1984 o, aux_lem_24715 o, aux_lem_5194 o, aux_lem_7468 o, aux_lem_31280 o, aux_lem_27947 o, aux_lem_29894 o,
    aux_lem_7316 o, aux_lem_20645 o, aux_lem_28377 o, aux_lem_27751 o, aux_lem_25444 o, aux_lem_25270 o, aux_lem_21001 o, aux_lem_1895 o, aux_lem_26516 o,
    aux_lem_14610 o, aux_lem_16239 o, aux_lem_20745 o, aux_lem_28796 o, aux_lem_24004 o, aux_lem_20886 o, aux_lem_6879 o, aux_lem_23568 o,
    aux_lem_27032 o, aux_lem_16371 o⟩
theorem aux_sym_822 (h : ∀ S, aux_sym_6671.auxDef_37 S) : ∃ S, aux_sym_6671.aux_sym_7375 S := Nonempty.elim (aux_lem_9421 ⟨⟩) fun S =>
  ⟨S, aux_lem_29248 ⟨⟩ S (h S) (aux_lem_7823 ⟨⟩ S (h S)) (aux_lem_11005 ⟨⟩ S)⟩

theorem aux_sym_173 (h : ∀ S, aux_sym_6671.auxDef_37 S) : aux_sym_6671.auxDef_902 := aux_sym_6671.AuxNs165.aux_decl_766 aux_decl_410 (aux_lem_3175 ⟨⟩) (aux_decl_162 h) (aux_sym_822 h)
theorem aux_decl_363 (h : ∀ S, aux_sym_6671.auxDef_37 S) : aux_sym_6671.auxDef_267 := aux_sym_6671.AuxNs165.finiteness aux_decl_410 (aux_lem_3175 ⟨⟩) (aux_decl_162 h) (aux_sym_822 h)

end AuxNs813
