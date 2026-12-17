import Proofs.Polynomial.PolyComputable4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace70

namespace aux_sym_5167.AuxNs2369
open AuxNs3019.AuxNs6255 Module NumberField Polynomial

def UniformModelInternal (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), 2 ≤ C.aux_sym_2928 →
  G C.aux_sym_2928 < ENat.card C.AuxStruct13 → ∃ (P : F[X][X]) (t y : C.field), AuxNs6188 P t y ∧ AuxNs3019.AuxNs6255.auxDef_682 P (G C.aux_sym_2928) ∧
    aux_decl_136 P ≤ G (C.aux_sym_2928 + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem aux_sym_8238.aux_sym_3265 (w : aux_sym_8238) {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) : AuxNs699 F C.field ∧
    C.aux_sym_2928 = AuxNs3019.AuxNs6255.aux_sym_2928 F C.field ∧ ENat.card C.AuxStruct13 = (aux_decl_252 F C.field).encard := by
  obtain ⟨h, aux_sym_4531, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) aux_sym_4531, ENat.card_congr e⟩

theorem aux_lem_14603 (w : aux_sym_8238) {G : ℕ → ℕ} (h : numberFieldFinrankDef_15 G) : UniformPointsInternal G := fun F _ _ C two => by
  obtain ⟨aux_sym_5632, gen, card⟩ := w.aux_sym_3265 C
  rw [gen] at two ⊢
  exact card ▸ h F _ aux_sym_5632 two

theorem aux_lem_11371 (w : aux_sym_8238) {G : ℕ → ℕ} (h : numberFieldPolyFinrankDef_41 G) : UniformModelInternal G := fun F _ _ C two many => by
  obtain ⟨aux_sym_5632, gen, card⟩ := w.aux_sym_3265 C
  rw [gen] at two many ⊢
  exact h F _ aux_sym_5632 two (card ▸ many)

end aux_sym_5167.AuxNs2369
