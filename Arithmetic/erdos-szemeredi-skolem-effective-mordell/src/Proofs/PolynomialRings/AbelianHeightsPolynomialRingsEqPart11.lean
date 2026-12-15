module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

theorem polynomial_rings_eq_lem_3768 : IsArtinGaloisEqPred1604 := by
  intro h_step_hyp_55074 hMul h_step_hyp_5940 h_step_hyp_42394 h_step_hyp_1640 h_step_hyp_6240 g
  obtain ⟨M₀, h_step_hyp_8892, h_step_hyp_59192⟩ := h_step_hyp_55074 g
  refine ⟨M₀, h_step_hyp_8892, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_step_hyp_50860 F _ _ ρ hcone m m' hreg h_step_hyp_50286 s
  obtain ⟨τ', σ, ε, hp⟩ := h_step_hyp_59192 M hM hdvd τ hτ L i y hy hζ h_step_hyp_50860 F ρ hcone s
  obtain ⟨hτ', hε, det_exists_lem_30, -, -, hsep⟩ := id hp
  have h_step_hyp_61424 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := by
    intro h
    apply h_step_hyp_1640 g M hM L i τ hτ
    unfold IsMvpolyPolyPropPred40 at hcone
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  obtain ⟨c', hc'⟩ := h_step_hyp_42394 g M hM L F ρ s τ' σ ε m' hτ' hε det_exists_lem_30 hsep hreg
  have sumDef_264 : m.sum_eq_lem_32 = (1 : mvpolyPolyDef_804 hM ρ) • m'.sum_eq_lem_32 := by
    rw [one_smul]
    exact h_step_hyp_50286
  have hd := hMul g M hM L F ρ s τ' σ ε m m' 1 hτ' hε det_exists_lem_30 sumDef_264
  have h1 := h_step_hyp_5940 g M L F ρ s τ' σ ε hτ' hε det_exists_lem_30 1
  have hc : ∀ᵐ z, mvpolyPolyDef_400 hM m s τ' σ ε z = c' := by
    filter_upwards [hd, h1, hc'] with z hz h_eq_hyp_2000 hcz
    have matrix_linear_le_lem_796 : ((1 : mvpolyPolyDef_804 hM ρ) : F) = algebraMap L F 1 := by simp
    rw [hz, hcz, matrix_linear_le_lem_796, h_eq_hyp_2000, map_one, one_mul]
  rw [h_step_hyp_6240 g M hM L F ρ s τ' σ ε m c' hp h_step_hyp_61424 hc, h_step_hyp_6240 g M hM L F ρ s τ' σ ε m' c' hp h_step_hyp_61424 hc']

end Arithmetic2.AbelianHeights
