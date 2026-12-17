module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Galois.GaloisNumberFieldZmodLe2
public import Proofs.Galois.GaloisNumberFieldZmodEq3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3964

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_sum_ne_zero_lem_3 (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (r : ℕ) (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → (∀ b, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AuxNs421 m r q → E.AuxNs421 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → AuxNs2220 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → aux_sym_7739 k = aux_sym_7739 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894)
            (E.S.aux_sym_344 (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)) ≤
          ∑ b, (E.A : ℝ) * sumDef_210 m (Θ b) + s * E.logCardDef_10 κ q + E.g.β * (E.Z ^ k)⁻¹ ∧
        s * E.logCardDef_10 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (E.S.aux_sym_344 (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)) := by
  intro aux_sym_6518 k
  obtain ⟨k₁, c₁, h₁⟩ := aux_sym_10207.AuxNs4356.aux_decl_293 hH aux_sym_6518 k
  obtain ⟨k₂, c₂, h₂⟩ := aux_sym_10207.AuxNs4356.aux_decl_171 hH aux_sym_6518 k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r Θ s h_step_23016 h_step_29834 hS hS' hr hΘ hsA hβ f hf hd
  have hz : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_47027 : ∀ i, i ≤ max k₁ k₂ → ∀ b, E.AuxNs2658 m r (E.Z ^ i)⁻¹ (Θ b) := fun i hi b =>
    AuxNs3964.AuxNs2658.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hz) _) (pow_le_pow_right₀ hz hi)) (h_step_29834 b)
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) aux_sym_7739 m q q' X aux_sym_7894 hF r Θ s h_step_23016 (h_step_47027 k₁ (le_max_left _ _)) hS hS' hr hΘ
      hsA hβ f hf hd,
    h₂ E (hE.mono (le_max_right _ _)) aux_sym_7739 m q q' X aux_sym_7894 hF r Θ s h_step_23016 (h_step_47027 k₂ (le_max_right _ _)) hS hS' hr hΘ
      hsA hβ f hf hd⟩

end aux_sym_10207.AuxNs3964

end
