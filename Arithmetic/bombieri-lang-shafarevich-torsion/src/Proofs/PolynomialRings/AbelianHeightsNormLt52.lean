module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

private theorem norm_lt_lem_52 {x : ENNReal} {t : ℂ} (ht : t ≠ 0) (hx : 0 < x)
    (hx' : x < ⊤) : 0 < (‖t‖₊ : ENNReal) ^ 2 * x ∧ (‖t‖₊ : ENNReal) ^ 2 * x < ⊤ := by
  have ht' : (‖t‖₊ : ENNReal) ≠ 0 := by simpa using ht
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 ht') hx.ne', ENNReal.mul_lt_top ?_ hx'⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem polynomial_rings_eq_lem_1422 : IsArtinGaloisEqPred32 := by
  intro h_step_hyp_55074 h_step_hyp_35448 h_step_hyp_5940 h_step_hyp_42394 h_step_hyp_1640 h_step_hyp_6240 g
  obtain ⟨M₀, h_step_hyp_8892, h_step_hyp_22458⟩ := h_step_hyp_55074 g
  refine ⟨M₀, h_step_hyp_8892, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hρ m m' a ha sumDef_264 hreg s
  obtain ⟨τ', σ, ε, h_step_hyp_58940⟩ := h_step_hyp_22458 M hM hdvd τ hτ L i y hy hζ h_step_hyp_50860 F ρ hρ s
  obtain ⟨hS, hε, det_exists_lem_30, -, -, hsep⟩ := id h_step_hyp_58940
  have h0 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
    intro h
    apply h_step_hyp_1640 g M hM L i τ hτ
    rw [← hρ]
    exact RingHom.mem_ker.2 h
  obtain ⟨c', hc'⟩ := h_step_hyp_42394 g M hM L F ρ s τ' σ ε m' hS hε det_exists_lem_30 hsep hreg
  have hdm := h_step_hyp_35448 g M hM L F ρ s τ' σ ε m m' (algebraMap L _ a) hS hε det_exists_lem_30 sumDef_264
  have hra := h_step_hyp_5940 g M L F ρ s τ' σ ε hS hε det_exists_lem_30 a
  have hm : ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = s a * c' := by
    filter_upwards [hdm, hra, hc'] with z h1 h2 h3
    rw [h1, h3, ← h2]
    rfl
  have e1 := h_step_hyp_6240 g M hM L F ρ s τ' σ ε m' c' h_step_hyp_58940 h0 hc'
  have e2 := h_step_hyp_6240 g M hM L F ρ s τ' σ ε m (s a * c') h_step_hyp_58940 h0 hm
  obtain ⟨hpos, hlt⟩ := hreg s
  rw [e1] at hpos hlt
  have hsa : s a ≠ 0 := (map_ne_zero s).2 ha
  rw [e2, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc]
  exact norm_lt_lem_52 hsa hpos hlt

end Arithmetic2.AbelianHeights
