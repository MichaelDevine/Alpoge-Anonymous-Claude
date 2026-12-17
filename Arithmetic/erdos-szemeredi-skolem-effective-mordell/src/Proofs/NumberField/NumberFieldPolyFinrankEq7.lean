import Proofs.General.AuxDefs46
import Proofs.General.AuxLemmas768

namespace aux_sym_5167.AuxNs2369
open AuxNs3019.AuxNs6255 Module NumberField Polynomial

theorem card_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) : AuxNs699 F C.field ∧
    C.aux_sym_2928 = AuxNs3019.AuxNs6255.aux_sym_2928 F C.field ∧ ENat.card C.AuxStruct13 = (aux_decl_252 F C.field).encard := by
  obtain ⟨h, aux_sym_4531, -, e, -⟩ := aux_sym_4681 F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) aux_sym_4531, ENat.card_congr e⟩

theorem aux_lem_21008 {G : ℕ → ℕ} (h : numberFieldFinrankDef_15 G) : UniformPointsInternal G := fun F _ _ C two => by
  obtain ⟨aux_sym_5632, gen, card⟩ := card_eq_of_number_field_lem C
  rw [gen] at two ⊢
  exact card ▸ h F _ aux_sym_5632 two

theorem uniformPoints_count : UniformPointsInternal fun b => ack 11 (b + 5) := aux_lem_21008 AuxNs500.aux_lem_18481

end aux_sym_5167.AuxNs2369
