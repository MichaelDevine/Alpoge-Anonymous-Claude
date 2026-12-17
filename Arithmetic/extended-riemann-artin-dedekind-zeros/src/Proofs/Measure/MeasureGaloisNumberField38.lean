module

public import Proofs.Measure.MeasureGaloisNumberFieldLe29
public import Proofs.Measure.MeasureGaloisNumberField247
public import Proofs.Measure.MeasureGaloisNumberFieldEq40
public import Proofs.Measure.MeasureGaloisNumberField140
public import Proofs.Measure.MeasureGaloisNumberFieldLe6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_11615 {E : AuxNs3964 L} {m r : ℕ} {δ δ' : ℝ} {a : aux_sym_4209 L} (h : E.AuxNs2658 m r δ a) (hδ : δ ≤ δ') :
    E.AuxNs2658 m r δ' a := by
  intro q q' _ _ X X' h1 h2 h3 h4 h5
  exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ

theorem aux_le_lem_7707 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 F.auxDef_5833) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.aux_sym_594 (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535)) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := AuxNs4305.aux_le_lem_4868 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := AuxNs4305.aux_le_lem_3510 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := AuxNs4305.aux_le_lem_1964 hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := AuxNs4305.aux_le_lem_2528 hH (k + 1)
  obtain ⟨h_step_22847, h_step_17870, h₅⟩ := AuxNs4305.aux_le_lem_10388 hH (k + 1)
  refine ⟨max k₁ (max k₂ (max k₃ (max k₄ h_step_22847))), max c₁ (max c₂ (max c₃ (max c₄ h_step_17870))), ?_⟩
  intro E hE F hR
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_5944
  have h_step_29834 : ∀ j, j ≤ max k₁ (max k₂ (max k₃ (max k₄ h_step_22847))) → E.AuxNs2658 F.m F.r (E.Z ^ j)⁻¹ (E.aux_sym_8338 F.v) :=
    fun j hj => aux_lem_11615 hR (inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_5944 hj))
  have e₁ := h₁ E (hE.mono (by omega)) F (h_step_29834 k₁ (by omega))
  have e₂ := h₂ E (hE.mono (by omega)) F (h_step_29834 k₂ (by omega))
  have e₃ := h₃ E (hE.mono (by omega)) F (h_step_29834 k₃ (by omega))
  have e₄ := h₄ E (hE.mono (by omega)) F (h_step_29834 k₄ (by omega))
  have e₅ := h₅ E (hE.mono (by omega)) F (h_step_29834 h_step_22847 (by omega))
  have h_step_2030 : 5 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_step_45489 : (0 : ℝ) < E.Z ^ k := pow_pos h_step_1054 k
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    have h5 : 5 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_step_1054]
      linarith [E.aux_sym_5516]
    calc (E.Z ^ k)⁻¹ * (5 * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr h_step_45489.le)
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hβ : E.g.β * (5 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left h_step_2030 E.g.fld_2271.le
  linarith

end aux_sym_10207.AuxNs3964

end
