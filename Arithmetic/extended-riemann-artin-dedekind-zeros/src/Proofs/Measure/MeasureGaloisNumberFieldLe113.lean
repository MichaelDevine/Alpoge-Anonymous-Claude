module

public import Proofs.Measure.MeasureGaloisNumberField3
public import Proofs.Measure.MeasureGaloisNumberFieldLe234
public import Proofs.Measure.MeasureGaloisNumberFieldLe44
public import Proofs.Measure.MeasureGaloisNumberFieldLe288
public import Proofs.Measure.MeasureGaloisNumberFieldLe238
public import Proofs.Measure.MeasureGaloisNumberFieldLe76

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_4472 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) + (E.A : ℝ) * aux_sym_2804 F.aux_sym_7479 ^ 2 -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.aux_sym_9900 j) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := AuxNs3204.aux_le_lem_7499 hH κ (k + 1)
  obtain ⟨c₂, h₂⟩ := AuxNs3204.aux_le_lem_3668 hH κ (k + 1)
  obtain ⟨c₃, h₃⟩ := AuxNs3204.aux_le_lem_258 hH κ (k + 1)
  obtain ⟨c₄, h₄⟩ := AuxNs3204.aux_le_lem_1370 hH κ (k + 1)
  obtain ⟨h_step_17870, h₅⟩ := AuxNs3204.aux_le_lem_9659 hH κ (k + 1)
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ h_step_17870))), ?_⟩
  intro E hE F hM j
  have hU := AuxNs3204.aux_lem_10837 F j
  have e₁ := h₁ E (hE.mono (by omega)) F hM j
  have e₂ := h₂ E (hE.mono (by omega)) F hM j
  have e₃ := h₃ E (hE.mono (by omega)) F hM _ hU
  have e₄ := h₄ E (hE.mono (by omega)) F hM _ hU
  have e₅ := h₅ E (hE.mono (by omega)) F hM
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_5944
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
