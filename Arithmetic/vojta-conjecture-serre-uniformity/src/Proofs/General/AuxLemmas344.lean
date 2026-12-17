import Proofs.General.AuxLeLemmas30
import Proofs.NumberField.NumberFieldLe3
import Proofs.NumberField.NumberFieldMvpolyFinrankLe13

namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs1571

theorem aux_lem_3756 : auxDef_5985 := by
  intro aux_sym_9614 aux_sym_2575 hsum h_step_40890 h_step_35269 h_step_27730 h_step_11174 h_step_38838 h_step_32683 h_step_20474 h_step_13571 h_step_48341 g P T m k N f 𝒞 p s h_step_35907 h_step_55255 h𝒞 _ hps
    F _ _ y hy
  obtain ⟨h_step_19720, -, h_step_53332⟩ := aux_sym_2575 (g + 1)
  obtain ⟨-, -, -, aux_sym_5024⟩ := h_step_53332 (aux_sym_6031 (g + 1)) h_step_19720
  have hKM := h_step_27730 (g + 1) _ _ (aux_sym_5024 0 _ fun _ => le_rfl)
  have h12 := aux_sym_5024 1 _ fun _ => le_rfl
  have h_step_29835 := h_step_35269 (g + 1) _ _ h12
  have h23 := aux_sym_5024 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨h_step_47354, h_step_35702, h_step_20001, hC⟩ := aux_le_lem_1607 aux_sym_2575 hm
  exact finrank_aeval_le_of_number_field_lem_3 hsum h_step_40890 (h_step_38838 (g + 1) _ _ h23 h_step_29835 (h_step_11174 (g + 1) _ _ h12 hKM))
    (h_step_32683 (g + 1) _ _ h23 h_step_29835) (h_step_20474 _ (g + 1) _ _ h23 h_step_29835 (h_step_13571 aux_sym_9614 _ h_step_48341)) h_step_35907 h_step_55255 h𝒞 hps F hy
    (by have := h_step_55255.1; omega) h_step_47354 h_step_35702 h_step_20001 (le_of_number_field_lem_47 aux_sym_9614 F _) fun R hR => le_of_number_field_lem_83 aux_sym_9614 F (hC R hR)

end aux_sym_5167.AuxNs395
