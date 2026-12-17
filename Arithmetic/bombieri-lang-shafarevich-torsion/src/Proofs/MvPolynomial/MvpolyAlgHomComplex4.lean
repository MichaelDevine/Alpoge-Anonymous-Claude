import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.IntermediateField.IntermediateFieldMod8

set_option autoImplicit false
namespace aux_sym_4033
open MvPolynomial

theorem aux_lem_20376 : AuxNs1184 → aux_sym_8954 → mvpolyAlgHomComplexDef_13 := by
  intro fb aux_sym_5923 n d N s e k K _ _ _ _ x g F hd hx _ hF hs hm
  have : CharZero k := (algebraMap k ℂ).charZero
  have key := AuxNs1218.aux_iff_lem_2041 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb n d k K F _ hd hF hs (AuxNs1218.aux_lem_30178 e x fun l => aeval x (g l))
    fun T hT O hO h_step_21574 => hm O hO ((key O).1 ⟨T, hT, h_step_21574⟩)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Or.inl ⟨h, fun α => AuxNs1218.aux_lem_2098 _ _ (h3 α)⟩
  refine Or.inr ⟨p, m, τ, fun i => f * aux_sym_62 τ i, hp, (aux_sym_5923 k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, aux_sym_10106⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h_step_21241, h_step_256⟩ := (aux_sym_5923 k K p m τ (f * aux_sym_62 τ i)).2 O _ ρ hO h5 (aux_sym_10106 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h_step_21241 a e i).1, fun hb => (h_step_21241 a e i).2 ((key O).2 hb)⟩, h_step_256⟩

end aux_sym_4033
