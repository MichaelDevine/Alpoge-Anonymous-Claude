module

public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisField

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial Corollaries.Curves

namespace CoreArithmeticNs3192

theorem core_arithmetic_prop_lem_2728 {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (h_step_hyp_29208 : CombinatoricsGraphNs10 F K')
    (e : ι ≃ h_step_hyp_29208.WittSubspaceNs16) (f : ι → K') (hf : ∀ a, f a = h_step_hyp_29208.s (e a)) (hreg : ∀ a, LinearRecurrenceNs F h_step_hyp_29208.t (f a)) :
    h_step_hyp_29208.Smooth2 := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end CoreArithmeticNs3192

open CoreArithmeticNs3192 in
theorem core_arithmetic_eq_lem_18914 : CoreArithmeticNs3192 := by
  intro h_step_hyp_24732 h_step_hyp_49784 h_step_hyp_42768 h_step_hyp_60506 h_step_hyp_42626 h_step_hyp_55878 k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, h_step_hyp_8702, h_finite_hyp_156⟩ := h_step_hyp_42768 k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', h_le_hyp_8134⟩ := h_step_hyp_24732 k K G t y 𝓑 hG h_step_hyp_8702
  obtain ⟨Γ₂, h_step_hyp_62650⟩ := h_step_hyp_49784 h_step_hyp_42626 h_step_hyp_55878 k K G t y 𝓑 hK hG h_step_hyp_8702 h_finite_hyp_156 Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : IsTendstoExistsPred6 z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : IsTendstoExistsPred6 z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, val_fld_1804, hwt, hwy, hreg⟩ := h_step_hyp_62650 F z hz₂ K' t' y' hG'
  obtain ⟨h_step_hyp_29208, e, h_step_hyp_24416, hs⟩ := h_le_hyp_8134 F z hz₁ K' t' y' hG' w hw val_fld_1804 hwt hwy
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : h_step_hyp_29208.Smooth2 :=
    core_arithmetic_prop_lem_2728 h_step_hyp_29208 e (fun a => w.val (𝓑.s a)) hs (fun a => h_step_hyp_24416 ▸ hreg a)
  rw [((h_step_hyp_60506 F K' h_step_hyp_29208).2.2.2.1 polynomial_rings_eq_of_mvpoly_poly_lem_560), ((h_step_hyp_60506 k K 𝓑).2.2.2.1 h_finite_hyp_156), Fintype.card_congr e]

end Arithmetic2.CoreArithmeticNs3454
