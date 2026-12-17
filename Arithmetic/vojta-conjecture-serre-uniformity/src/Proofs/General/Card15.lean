module
public import Proofs.Derivation.DerivationMvpolyMatrix4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Fintype (card)

theorem aux_lem_23034 (frame : AuxNs3084) (types : AuxNs3291) (aux_sym_2624 : AuxNs6755)
    (h_step_41756 : AuxNs1932) (push : AuxNs6097) (aux_sym_9480 : logDef_75) : auxDef_2343 := by
  intro aux_sym_9647 h_step_8355 h_step_13926 aux_sym_5650 dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha h_step_47722
    h_step_29544 hbasis h_step_12634 hind h_step_9445
  obtain ⟨hs, h_step_4123, h_step_14704, hX, m, h_step_16030, h_step_51702⟩ := h_step_47722
  obtain ⟨h1, h2, h3, h4, h5⟩ := aux_sym_9480 a L m X J ha h_step_4123 hX h_step_16030
  have aux_sym_5952 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) h_step_16030
  have ready : 𝒢.AuxNs1374 a X L 2 :=
    ((((h_step_13926 ℚ 𝒢 a X L).2.2.2.2.2.2 (aux_sym_4185 a 9 * L) J ⟨hs, h_step_4123, h_step_14704, hX, m, h_step_16030, h_step_51702⟩).2
      a L (aux_sym_4185 a 9 * L) hs h_step_4123 h_step_14704).2.1 2) (by omega)
  obtain ⟨I, P, hI, aux_sym_6395, h_step_31574, hP⟩ :=
    frame h_step_13926 aux_sym_5650 dependent 𝒢 a X L ι κ β f v u ready h_step_29544.1 hbasis h_step_12634 hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) h_step_29544.1.1
  obtain ⟨H, h_step_8519, h_step_21154, h_step_33967⟩ := aux_sym_2624 aux_sym_9647 h_step_8355 types a X (L + aux_sym_4185 a 2)
    (2 * (m + 1) * size (One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2) + aux_sym_4185 a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.aux_sym_6674 u f) I P ha h3 h_step_29544.1.1 hX aux_sym_5952 (fun l => (h_step_29544.1.2 l).2)
    h_step_29544.2 hI aux_sym_6395 hP h4 h_step_9445
  obtain ⟨p, hp0, h_step_28976, h_step_22459⟩ := push h_step_13926 h_step_41756 𝒢 a X L
    (One.auxDef_4408 (2 * a + 1) a (L + aux_sym_4185 a 2)) (aux_sym_4185 a 9 * L) m J β (f ∘ I) H hs hβ h_step_4123
    (by omega) h1 hX (fun b => (h_step_29544.1.2 (I b)).1) h_step_31574 h_step_8519 h_step_21154 h_step_33967 h5
  exact h_step_51702 p hp0 h_step_28976 h_step_22459

end aux_sym_5167.V.AuxNs1303
