module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldExists10
public import Proofs.Measure.MeasureGaloisNumberFieldLe137
public import Proofs.Measure.MeasureGaloisNumberFieldLe16
public import Proofs.Measure.MeasureGaloisNumberField112
public import Proofs.Measure.MeasureGaloisNumberFieldEq61

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs865

theorem card_sum_le_lem_17 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q i)) → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.auxDef_4480 X →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q X)) ≤ ∑ i, sumDef_210 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := AuxNs2437.zmod_card_le_lem_13 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := AuxNs2437.zmod_card_le_lem_15 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := AuxNs2437.zmod_card_le_lem_16 (L := L) κ (k + 1)
  obtain ⟨c₄, h₄⟩ := AuxNs2437.card_sum_le_lem_52 (L := L) κ (k + 1)
  refine ⟨k₂, max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X hι hr hb hc h_step_31698 h_step_51285 htop aux_sym_5952
  obtain ⟨D, H, hU⟩ := AuxNs2437.aux_lem_31689 E r q X aux_sym_5952
  have e₁ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc h_step_51285
    htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc h_step_31698
    h_step_51285 htop hU
  have e₃ := h₃ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc h_step_51285
    htop hU
  have e₄ := h₄ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc h_step_51285
    htop hU
  have aux_sym_1266 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  have h_step_45489 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos aux_sym_1266 k)
  have h_step_12450 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.aux_sym_5516])
  have aux_sym_5944 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  linarith

end AuxNs865

end aux_sym_10207.AuxNs3964

end
