module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}

private lemma IsModelOfInternal.aux_lem_18078 (hW : IsModelOfInternal W E) (h : AuxNs3178 W W') :
    IsModelOfInternal W' E := by
  obtain ⟨C, hC⟩ := hW
  obtain ⟨r, s, t, rfl⟩ := h
  refine ⟨VariableChange.baseChange ⟨1, r, s, t⟩ ℚ_[p] * C, ?_⟩
  rw [mul_smul, hC]
  exact map_variableChange _ _ _

private lemma AuxNs3178.aux_sym_4008 (h : AuxNs3178 W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma IsModelOfInternal.aux_ne_zero_lem_418 (hW : IsModelOfInternal W E) (hE : E.Δ ≠ 0) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE (by simpa using h)

private lemma IsModelOfInternal.aux_lem_25940 (hW : IsModelOfInternal W E) (h : AuxNs631 W 1 2 3 4 6) :
    ∃ W₁ : WeierstrassCurve ℤ_[p], IsModelOfInternal W₁ E ∧ W.Δ = (p : ℤ_[p]) ^ 12 * W₁.Δ := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩ * C, ?_⟩, ?_⟩
  · rw [mul_smul, hC]
    ext <;> simp [variableChange_def, baseChange, h₁, h₂, h₃, h₄, h₆] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄, h₆]
    ring

private lemma weierstrass_eq_lem_9 (h_step_43166 : weierstrassPrimeDef_40) (hE : E.Δ ≠ 0) (n : ℕ) :
    ∀ W : WeierstrassCurve ℤ_[p], W.Δ.valuation = n → IsModelOfInternal W E →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), IsModelOfInternal W' E ∧ weierstrassDef_58 W' κ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  obtain ⟨W', hT, ⟨κ, hκ⟩ | h_step_26621⟩ := h_step_43166 p W (hW.aux_ne_zero_lem_418 hE)
  · exact ⟨W', κ, hW.aux_lem_18078 hT, hκ⟩
  obtain ⟨W₁, hW₁, hΔ⟩ := (hW.aux_lem_18078 hT).aux_lem_25940 h_step_26621
  have hΔ₁ : W₁.Δ ≠ 0 := hW₁.aux_ne_zero_lem_418 hE
  refine ih _ ?_ W₁ rfl hW₁
  rw [← hn, ← hT.aux_sym_4008, hΔ, PadicInt.valuation_p_pow_mul _ _ hΔ₁]
  omega

theorem aux_lem_17480 : auxDef_9535 := by
  intro h_step_43166 p _ E hE
  obtain ⟨C, hC⟩ := exists_isIntegral ℤ_[p] E
  exact weierstrass_eq_lem_9 h_step_43166 hE _ (integralModel ℤ_[p] (C • E)) rfl
    ⟨C, (baseChange_integralModel_eq ℤ_[p] (C • E)).symm⟩

end AuxNs3019.AuxNs531
