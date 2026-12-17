module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly58

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial AuxNs3019.AuxNs6255

namespace AuxNs5456

theorem aux_lem_23266 {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (h_step_25804 : AuxNs143 F K')
    (e : ι ≃ h_step_25804.AuxNs73) (f : ι → K') (hf : ∀ a, f a = h_step_25804.s (e a)) (hreg : ∀ a, AuxNs19 F h_step_25804.t (f a)) :
    h_step_25804.auxDef_101 := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end AuxNs5456

open AuxNs5456 in
theorem aux_lem_24569 : AuxNs5456 := by
  intro h_step_21885 h_step_44073 h_step_37763 h_step_53547 h_step_37631 h_step_49494 k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, h_step_7644, h_step_37615⟩ := h_step_37763 k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', h_step_29188⟩ := h_step_21885 k K G t y 𝓑 hG h_step_7644
  obtain ⟨Γ₂, h_step_55465⟩ := h_step_44073 h_step_37631 h_step_49494 k K G t y 𝓑 hK hG h_step_7644 h_step_37615 Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : auxDef_6647 z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : auxDef_6647 z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, aux_sym_3171, hwt, hwy, hreg⟩ := h_step_55465 F z hz₂ K' t' y' hG'
  obtain ⟨h_step_25804, e, h_step_21630, hs⟩ := h_step_29188 F z hz₁ K' t' y' hG' w hw aux_sym_3171 hwt hwy
  have aux_sym_4595 : h_step_25804.auxDef_101 :=
    aux_lem_23266 h_step_25804 e (fun a => w.val (𝓑.s a)) hs (fun a => h_step_21630 ▸ hreg a)
  rw [((h_step_53547 F K' h_step_25804).2.2.2.1 aux_sym_4595), ((h_step_53547 k K 𝓑).2.2.2.1 h_step_37615), Fintype.card_congr e]

end aux_sym_5167.aux_sym_9420
