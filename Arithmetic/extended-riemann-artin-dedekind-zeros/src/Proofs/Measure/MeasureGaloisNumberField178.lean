module

public import Proofs.Measure.MeasureGaloisNumberFieldLe10
public import Proofs.Measure.MeasureGaloisNumberField122
public import Proofs.Measure.MeasureGaloisNumberFieldLe278
public import Proofs.Measure.MeasureGaloisNumberFieldEq114
public import Proofs.Measure.MeasureGaloisNumberFieldMem
public import Proofs.Measure.MeasureGaloisNumberFieldLe273

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs2213.aux_lem_11615 {E : AuxNs3964 L} {m r : ℕ} {δ δ' : ℝ} {a : aux_sym_4209 L} (h : E.AuxNs2658 m r δ a)
    (hδ : δ ≤ δ') : E.AuxNs2658 m r δ' a := by
  intro q q' _ _ X X' hq hq' hX hX' hpr
  exact le_trans (h q q' X X' hq hq' hX hX' hpr) hδ

theorem aux_le_lem_3437 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 F.u) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 F.finsetDef_305) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := AuxNs2213.aux_le_lem_10550 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := AuxNs2213.aux_lem_25917 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := AuxNs2213.aux_le_lem_2400 hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := AuxNs2213.aux_le_lem_3948 hH (k + 1)
  obtain ⟨h_step_22847, h_step_17870, h₅⟩ := AuxNs2213.aux_le_lem_9849 hH (k + 1)
  obtain ⟨h_step_1136, c₆, h₆⟩ := AuxNs2213.aux_le_lem_7120 hH (k + 1)
  refine ⟨k₁ + k₂ + k₃ + k₄ + h_step_22847 + h_step_1136, c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆, ?_⟩
  intro E hE F hR
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_29834 : ∀ k₀ : ℕ, k₀ ≤ k₁ + k₂ + k₃ + k₄ + h_step_22847 + h_step_1136 → E.AuxNs2658 F.m F.r (E.Z ^ k₀)⁻¹ (E.aux_sym_8338 F.v) := by
    intro k₀ hk₀
    refine AuxNs2213.aux_lem_11615 hR ?_
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hk₀)
  have s₁ := h₁ E (hE.mono (by omega)) F (h_step_29834 k₁ (by omega))
  have s₂ := h₂ E (hE.mono (by omega)) F (h_step_29834 k₂ (by omega))
  have s₃ := h₃ E (hE.mono (by omega)) F (h_step_29834 k₃ (by omega))
  have s₄ := h₄ E (hE.mono (by omega)) F (h_step_29834 k₄ (by omega))
  have s₅ := h₅ E (hE.mono (by omega)) F (h_step_29834 h_step_22847 (by omega))
  have s₆ := h₆ E (hE.mono (by omega)) F (h_step_29834 h_step_1136 (by omega))
  have hb : 0 < E.g.β := E.g.fld_2271
  have hi : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (by linarith) k)
  have h_step_12450 : E.Z⁻¹ * 6 ≤ 1 := by
    calc E.Z⁻¹ * 6 = 6 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_step_1806 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 = (E.g.β * (E.Z ^ k)⁻¹) * (E.Z⁻¹ * 6) := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_step_12450 (mul_pos hb hi).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end aux_sym_10207.AuxNs3964

end
