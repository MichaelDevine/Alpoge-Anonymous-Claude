import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

theorem aux_lem_22802 : auxDef_13778 := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs aux_sym_6778 hra hl hi aux_sym_9899 hcol h_step_9445
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (aux_sym_6778 j f q)
  · rcases o with _ | j
    · exact hF _ _ (aux_sym_9899 f)
    · exact hF _ _ (h_step_9445 j f)

end aux_sym_5167.AuxNs1036
