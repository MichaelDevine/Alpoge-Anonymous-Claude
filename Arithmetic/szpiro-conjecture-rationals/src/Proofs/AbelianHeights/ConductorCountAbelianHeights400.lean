module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}

private lemma IsModelOf.abelian_heights_prop_lem_400 (hW : IsModelOf W E) (h : AbelianHeightsNs274 W W') :
    IsModelOf W' E := by
  obtain ⟨C, hC⟩ := hW
  obtain ⟨r, s, t, rfl⟩ := h
  refine ⟨VariableChange.baseChange ⟨1, r, s, t⟩ ℚ_[p] * C, ?_⟩
  rw [mul_smul, hC]
  exact map_variableChange _ _ _

private lemma AbelianHeightsNs274.abelian_heights_eq_lem_1160 (h : AbelianHeightsNs274 W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma IsModelOf.abelian_heights_ne_zero_lem_120 (hW : IsModelOf W E) (hE : E.Δ ≠ 0) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE (by simpa using h)

private lemma IsModelOf.witt_exists_of_prime_lem (hW : IsModelOf W E) (h : HasCoefficientOrders W 1 2 3 4 6) :
    ∃ W₁ : WeierstrassCurve ℤ_[p], IsModelOf W₁ E ∧ W.Δ = (p : ℤ_[p]) ^ 12 * W₁.Δ := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩ * C, ?_⟩, ?_⟩
  · rw [mul_smul, hC]
    ext <;> simp [variableChange_def, baseChange, h₁, h₂, h₃, h₄, h₆] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄, h₆]
    ring

private lemma val_exists_lem_186 (h_eq_hyp_7540 : IsPrimeExistsPred168) (hE : E.Δ ≠ 0) (n : ℕ) :
    ∀ W : WeierstrassCurve ℤ_[p], W.Δ.valuation = n → IsModelOf W E →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), IsModelOf W' E ∧ IsAbsEqZeroPred26 W' κ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  obtain ⟨W', hT, ⟨κ, hκ⟩ | h_step_hyp_30152⟩ := h_eq_hyp_7540 p W (hW.abelian_heights_ne_zero_lem_120 hE)
  · exact ⟨W', κ, hW.abelian_heights_prop_lem_400 hT, hκ⟩
  obtain ⟨W₁, hW₁, hΔ⟩ := (hW.abelian_heights_prop_lem_400 hT).witt_exists_of_prime_lem h_step_hyp_30152
  have hΔ₁ : W₁.Δ ≠ 0 := hW₁.abelian_heights_ne_zero_lem_120 hE
  refine ih _ ?_ W₁ rfl hW₁
  rw [← hn, ← hT.abelian_heights_eq_lem_1160, hΔ, PadicInt.valuation_p_pow_mul _ _ hΔ₁]
  omega

theorem abelian_heights_eq_lem_1710 : IsWittSubspaceEqPred1078 := by
  intro h_eq_hyp_7540 p _ E hE
  obtain ⟨C, hC⟩ := exists_isIntegral ℤ_[p] E
  exact val_exists_lem_186 h_eq_hyp_7540 hE _ (integralModel ℤ_[p] (C • E)) rfl
    ⟨C, (baseChange_integralModel_eq ℤ_[p] (C • E)).symm⟩

end Corollaries.ConductorCount
