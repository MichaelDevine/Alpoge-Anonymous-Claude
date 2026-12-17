module
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

private theorem norm_ennreal_lt_of_complex_lem {x : ENNReal} {t : ℂ} (ht : t ≠ 0) (hx : 0 < x)
    (hx' : x < ⊤) : 0 < (‖t‖₊ : ENNReal) ^ 2 * x ∧ (‖t‖₊ : ENNReal) ^ 2 * x < ⊤ := by
  have ht' : (‖t‖₊ : ENNReal) ≠ 0 := by simpa using ht
  refine ⟨ENNReal.mul_pos (pow_ne_zero 2 ht') hx.ne', ENNReal.mul_lt_top ?_ hx'⟩
  exact ENNReal.pow_lt_top ENNReal.coe_lt_top

theorem aux_lem_6659 : auxDef_503 := by
  intro h_step_48755 h_step_31251 h_step_5197 h_step_37416 h_step_1423 h_step_5444 g
  obtain ⟨M₀, h_step_7816, h_step_19853⟩ := h_step_48755 g
  refine ⟨M₀, h_step_7816, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy hζ h_step_45035 F _ _ ρ hρ m m' a ha aux_sym_4336 hreg s
  obtain ⟨τ', σ, ε, h_step_52168⟩ := h_step_19853 M hM hdvd τ hτ L i y hy hζ h_step_45035 F ρ hρ s
  obtain ⟨hS, hε, aux_sym_5181, -, -, hsep⟩ := id h_step_52168
  have h0 : ρ (X (aux_sym_5276 hM)) ≠ 0 := by
    intro h
    apply h_step_1423 g M hM L i τ hτ
    rw [← hρ]
    exact RingHom.mem_ker.2 h
  obtain ⟨c', hc'⟩ := h_step_37416 g M hM L F ρ s τ' σ ε m' hS hε aux_sym_5181 hsep hreg
  have hdm := h_step_31251 g M hM L F ρ s τ' σ ε m m' (algebraMap L _ a) hS hε aux_sym_5181 aux_sym_4336
  have hra := h_step_5197 g M L F ρ s τ' σ ε hS hε aux_sym_5181 a
  have hm : ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ' σ ε z = s a * c' := by
    filter_upwards [hdm, hra, hc'] with z h1 h2 h3
    rw [h1, h3, ← h2]
    rfl
  have e1 := h_step_5444 g M hM L F ρ s τ' σ ε m' c' h_step_52168 h0 hc'
  have e2 := h_step_5444 g M hM L F ρ s τ' σ ε m (s a * c') h_step_52168 h0 hm
  obtain ⟨hpos, hlt⟩ := hreg s
  rw [e1] at hpos hlt
  have hsa : s a ≠ 0 := (map_ne_zero s).2 ha
  rw [e2, nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_assoc]
  exact norm_ennreal_lt_of_complex_lem hsa hpos hlt

end aux_sym_5167.aux_sym_6953
