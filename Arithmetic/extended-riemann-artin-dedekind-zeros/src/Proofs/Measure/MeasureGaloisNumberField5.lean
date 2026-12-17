module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe171
public import Proofs.Measure.MeasureGaloisNumberFieldLe38

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem star : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : aux_sym_4209 L) (b : ι → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      let β := E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂
        E.finsetDef_88 b (fun _ => E.P ^ e) T
      dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ Y ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
          (E.S.aux_sym_27 β) ≤ (E.Z ^ k)⁻¹ ∧
        |aux_sym_6129 (E.S.aux_sym_7528 X) (E.S.aux_sym_27 β) - sumDef_210 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := AuxNs5390.dist_card_le_lem (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := AuxNs5390.card_le_lem_324 (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr aux_sym_8919 hs f₁ f₂ f₃ f₄ fb r₀ r₁ aux_sym_8370 h_step_22274 h_step_11766 hU
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hδ : ∀ k₀, k₀ ≤ max k₁ k₂ → (E.Z ^ max k₁ k₂)⁻¹ ≤ (E.Z ^ k₀)⁻¹ := fun k₀ hk =>
    inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos aux_sym_5944) _) (pow_le_pow_right₀ aux_sym_5944 hk)
  have hR : ∀ (a : aux_sym_4209 L) (k₀ : ℕ), k₀ ≤ max k₁ k₂ → E.AuxNs2658 m r (E.Z ^ max k₁ k₂)⁻¹ a →
      E.AuxNs2658 m r (E.Z ^ k₀)⁻¹ a := fun a k₀ hk h => AuxNs2658.mono le_rfl le_rfl (hδ k₀ hk) h
  have hk₁ : k₁ ≤ max k₁ k₂ := le_max_left _ _
  have hk₂ : k₂ ≤ max k₁ k₂ := le_max_right _ _
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) m r e s₀ s₁ b X Y H T hι hr aux_sym_8919 hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₁ r₀) (hR _ _ hk₁ r₁) (fun z => hR _ _ hk₁ (aux_sym_8370 z)) h_step_22274 h_step_11766 hU,
    h₂ E (hE.mono (le_max_right _ _)) m r e s₀ s₁ b X Y H T hι hr aux_sym_8919 hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₂ r₀) (hR _ _ hk₂ r₁) (fun z => hR _ _ hk₂ (aux_sym_8370 z)) h_step_22274 h_step_11766 hU⟩

end aux_sym_10207.AuxNs3964

end
