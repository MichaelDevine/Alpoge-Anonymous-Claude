import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

theorem aux_lem_5984 (hcard : AuxNs1584) (hfb : mvpolyCardProdDef)
    (aux_sym_1520 : AuxNs2903) (hdb : AuxNs6830) (hln : AuxNs3127)
    (aux_sym_7077 : auxDef_2732) (hgn : AuxNs3520) (aux_sym_9763 : AuxNs5220) (h_step_42796 : auxDef_13778)
    (hfe : prodDef_80) (hfr : AuxNs2951) (h_step_48618 : AuxNs4781) (aux_sym_8919 : AuxNs649)
    (hul : AuxNs2900) (huf : AuxNs3736) (h_step_2567 : AuxNs4830)
    (h_step_22072 : AuxNs2267) (h_step_12282 : mvpolyDef_224) (h_step_51652 : AuxNs5757) (hfp : auxDef_9449)
    (hfd : AuxNs2105) (hfl : AuxNs1259) (hfc : AuxNs3847) : auxDef_4100 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_step_10179 : cardDef_60 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, h_step_43002⟩ := hdb hL hfb aux_sym_1520 s r D W T θ e t g φ P 𝓛 h_step_10179
  obtain ⟨-, -, hu, aux_sym_6589, h_step_35581, h_step_3470, hloc, hinv, aux_sym_9899⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_step_10179
  obtain ⟨h_step_1308, h_step_9445⟩ := h_step_42796 s r D W T θ e t g φ P 𝓛 h_step_43002 hu aux_sym_6589 h_step_35581 h_step_3470 hloc hinv aux_sym_9899
    (aux_sym_7077 hL s r D W T θ e t g φ P 𝓛 h_step_10179) (hgn hL s r D W T θ e t g φ P 𝓛 h_step_10179)
  refine ⟨aux_sym_758 s r φ, inferInstance, aux_decl_189 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_step_1308 _ _ _, fun j f => h_step_9445 _ _, aux_sym_9763 hL s r D W T θ e t g φ P 𝓛 h_step_10179⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE
    have h_step_22169 := h_step_2567 hfe s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE
    have hu' := h_step_22072 hfe hfr h_step_48618 s r D W T θ e t g φ P 𝓛 h_step_10179 h_step_43002 R c x E hE
    refine ⟨auxDef_7563 P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_step_22169 f j⟩⟩⟩, hu'.1, hu'.2,
      h_step_12282 hfe s r D W T θ e t g φ P 𝓛 h_step_10179 h_step_43002 h_step_1308 R c x E hE,
      h_step_51652 hfe s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE,
      aux_sym_8919 s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU aux_sym_5952 hE
    have hδ := hfd hfr h_step_48618 s r D W T θ e t g φ P 𝓛 h_step_10179 F c z hU aux_sym_5952
    have h_step_28353 := hfl hfe hfr h_step_48618 hfd s r D W T θ e t g φ P 𝓛 h_step_10179 F c z hF hU aux_sym_5952
    have hcol := hfc hfe hfr h_step_48618 hfd s r D W T θ e t g φ P 𝓛 h_step_10179 F c z hF hU aux_sym_5952
    refine ⟨auxDef_6660 z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(h_step_28353 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (aux_sym_8919 s r φ F 𝓛 c (auxDef_6660 z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (h_step_28353 (j.getD 0) f).1 o
      · exact (h_step_28353 (j.getD 0) f).2.1 l
      · exact (h_step_28353 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (h_step_28353 (j.getD 0) f).2.2.2.1 o
    · simp [aux_sym_271, auxDef_6660, aux_sym_636]
    · simp [aux_sym_7892, auxDef_6660, aux_sym_636]

end aux_sym_5167.AuxNs1036
