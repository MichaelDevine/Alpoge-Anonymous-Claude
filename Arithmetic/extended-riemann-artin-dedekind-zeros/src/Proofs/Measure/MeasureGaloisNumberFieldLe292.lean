module
public import Proofs.Measure.MeasureGaloisNumberField12
public import Proofs.Measure.MeasureGaloisNumberFieldLe22
public import Proofs.Measure.MeasureGaloisNumberFieldLe178
public import Proofs.Measure.MeasureGaloisNumberFieldLe158
public import Proofs.Metric.PrimeDistNnrealLe4
public import Proofs.Measure.MeasureIntegralGalois13
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Prime.PrimeEnnrealNnrealEq4
public import Proofs.Metric.PrimeDistNnreal
public import Proofs.Metric.PrimeDistNnrealLe3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_461 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] (N : ℕ) [NeZero N]
    (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : FinsetStruct w.toExt)
    (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p) (Q : AuxNs4385 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S),
    aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 (Q.us Q.D.c₀)) ≤
      aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') + K * Q.aux_sym_924 ^ K * (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  obtain ⟨K₁, hK₁, h₁⟩ := aux_le_lem_6845 (L := L)
  obtain ⟨K₂, hK₂, h₂⟩ := exp_le_lem_136 (L := L)
  obtain ⟨K₃, hK₃, h₃⟩ := exp_le_lem_129 (L := L)
  refine ⟨K₁ + K₂ + K₃, by linarith, ?_⟩
  intro w sc g c σ₀ aux_sym_7635 aux_sym_4725 h_step_41925 h_step_39495 aux_sym_5959 aux_sym_6145 aux_sym_8537 aux_sym_9517 N aux_sym_8646 aux_sym_4014 aux_sym_8364 C aux_sym_3762 aux_sym_9909 cp p S Q
  have hj := h₁ w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C cp p S Q
  set e : ℝ := (Q.aux_sym_10320 + sc.T⁻¹) ^ ((1 : ℝ) / 8) with he
  have hT : 0 ≤ sc.T⁻¹ := inv_nonneg.2 (by linarith [sc.aux_sym_5686])
  have he0 : 0 ≤ e := Real.rpow_nonneg (by linarith [Q.fld_2892]) _
  have aux_sym_5944 : ∀ k : ℝ, k ≤ K₁ + K₂ + K₃ → Q.aux_sym_924 ^ k ≤ Q.aux_sym_924 ^ (K₁ + K₂ + K₃) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le Q.fld_1782 hk
  have h_step_1054 : 0 ≤ Q.aux_sym_924 ^ (K₁ + K₂ + K₃) := Real.rpow_nonneg (by linarith [Q.fld_1782]) _
  have hb₁ : K₁ * Q.aux_sym_924 ^ K₁ * e ≤ K₁ * Q.aux_sym_924 ^ (K₁ + K₂ + K₃) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aux_sym_5944 _ (by linarith)) (by linarith)) he0
  have hs : aux_sym_6129 Q.auxDef_1458 Q.auxDef_2964 ≤ aux_sym_6129 (S.aux_sym_27 (Q.xs Q.D.c₀)) (S.aux_sym_27 Q.u') + (K₂ + K₃) * Q.aux_sym_924 ^ (K₁ + K₂ + K₃) * e := by
    rcases Q.aux_sym_6434 with ha | ha
    · have h := h₂ w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C cp p S Q ha
      have hb : K₂ * Q.aux_sym_924 ^ K₂ * e ≤ K₂ * Q.aux_sym_924 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aux_sym_5944 _ (by linarith)) (by linarith)) he0
      have h3 : 0 ≤ K₃ * Q.aux_sym_924 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_step_1054) he0
      nlinarith
    · have h := h₃ w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C cp p S Q ha
      have hb : K₃ * Q.aux_sym_924 ^ K₃ * e ≤ K₃ * Q.aux_sym_924 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (aux_sym_5944 _ (by linarith)) (by linarith)) he0
      have h2 : 0 ≤ K₂ * Q.aux_sym_924 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) h_step_1054) he0
      nlinarith
  nlinarith

end aux_sym_10207.AuxNs316
