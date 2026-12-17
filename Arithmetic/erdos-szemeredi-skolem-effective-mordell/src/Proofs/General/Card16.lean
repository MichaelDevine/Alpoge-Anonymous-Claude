module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly58

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open aux_sym_5167.V.AuxNs391
open Fintype (card)

theorem aux_lem_7679 (h_step_44231 : AuxNs4123) (hroots : mvpolyPolyLocalizationDef_3) (h_step_26873 : auxDef_10907)
    (htan : auxDef_8552) (hint : auxDef_10344) : auxDef_7773 := by
  intro place aux_sym_6266 ext a G G' aux_sym_5024 aux_sym_8921 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, aux_sym_2720⟩ := h_step_26873 aux_sym_6266 h_step_44231 γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place aux_sym_6266 ext h_step_44231 hroots a G G' aux_sym_5024 aux_sym_8921 γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, aux_sym_2720, ?_⟩
  intro S' _ _ t' h_step_43419 _ h_step_30317 b
  exact ⟨htan aux_sym_6266 ext h_step_44231 hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' h_step_43419 h_step_30317,
    fun I y hI aux_sym_6589 l => (hq b).2 S' t' h_step_43419 h_step_30317 I y hI aux_sym_6589 l⟩

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
