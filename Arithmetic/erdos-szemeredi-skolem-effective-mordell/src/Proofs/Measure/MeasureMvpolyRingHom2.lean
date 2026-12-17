module
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

theorem aux_lem_17025 : auxDef_10258 := by
  intro h_step_48755 hMul h_step_5197 h_step_37416 h_step_1423 h_step_5444 g
  obtain ⟨M₀, h_step_7816, h_step_52378⟩ := h_step_48755 g
  refine ⟨M₀, h_step_7816, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hcone m m' hreg h_step_44515 s
  obtain ⟨τ', σ, ε, hp⟩ := h_step_52378 M hM hdvd τ hτ L i y hy hζ h_step_45035 F ρ hcone s
  obtain ⟨hτ', hε, aux_sym_5181, -, -, hsep⟩ := id hp
  have h_step_54353 : ρ (X (aux_sym_5276 hM)) ≠ 0 := by
    intro h
    apply h_step_1423 g M hM L i τ hτ
    unfold mvpolyMatrixRingHomDef_8 at hcone
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  obtain ⟨c', hc'⟩ := h_step_37416 g M hM L F ρ s τ' σ ε m' hτ' hε aux_sym_5181 hsep hreg
  have aux_sym_4336 : m.aux_sym_198 = (1 : intermediateFieldMvpolyAlgHomDef_5 hM ρ) • m'.aux_sym_198 := by
    rw [one_smul]
    exact h_step_44515
  have hd := hMul g M hM L F ρ s τ' σ ε m m' 1 hτ' hε aux_sym_5181 aux_sym_4336
  have h1 := h_step_5197 g M L F ρ s τ' σ ε hτ' hε aux_sym_5181 1
  have hc : ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z = c' := by
    filter_upwards [hd, h1, hc'] with z hz h_step_11251 hcz
    have aux_sym_3753 : ((1 : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = algebraMap L F 1 := by simp
    rw [hz, hcz, aux_sym_3753, h_step_11251, map_one, one_mul]
  rw [h_step_5444 g M hM L F ρ s τ' σ ε m c' hp h_step_54353 hc, h_step_5444 g M hM L F ρ s τ' σ ε m' c' hp h_step_54353 hc']

end aux_sym_5167.aux_sym_6953
