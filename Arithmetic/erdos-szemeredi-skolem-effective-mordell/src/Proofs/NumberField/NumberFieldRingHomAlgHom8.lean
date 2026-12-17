module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq4
public import Proofs.NumberField.NumberFieldRingHomAlgHom6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
open NumberField IsDedekindDomain

theorem aux_lem_7864 (h_step_7499 : AuxNs764) (h_step_5171 : AuxNs5624) :
    auxDef_3686 := by
  intro h_step_11989 h_step_40563 h_step_48519 h_step_36283 hUp h_step_32598 h_step_53344 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_step_22640 hy _ hInt
    h_step_28045 aux_sym_4336 halg
  have aux_sym_8993 : ∃ x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ, IsTranscendenceBasis L x :=
    ⟨fun i => (m₀.coord i : intermediateFieldMvpolyAlgHomDef_5 hM ρ), m₀.isTranscendenceBasis⟩
  obtain ⟨S, hS⟩ := h_step_7499 h_step_11989 h_step_40563 h_step_36283 hUp g M hM L F ρ δ h_step_22640 h_step_28045 halg aux_sym_8993
  obtain ⟨L₁, _, _, a₁, h⟩ := aux_lem_8599 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)
    (fun L' K' _ _ _ _ _ _ w' => numberFieldMvpolyAlgHomDef_12 hM ρ δ K' w') S hS
    (fun w _ => h_step_5171 h_step_40563 hUp h_step_32598 h_step_53344 g M hM L F ρ δ h_step_22640 h_step_28045 halg aux_sym_8993 w)
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb c hc j hj w' => ?_⟩
  have h_step_13812 : j = b.comp a₁ :=
    RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
  subst h_step_13812
  exact AuxNs1271.aux_sym_4046 h_step_48519 g M hM L y F ρ m m₀ a N₁ δ hy hInt aux_sym_4336 halg L' K' _ hb w'
    (h L' K' b hb _ hj w') c hc

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
