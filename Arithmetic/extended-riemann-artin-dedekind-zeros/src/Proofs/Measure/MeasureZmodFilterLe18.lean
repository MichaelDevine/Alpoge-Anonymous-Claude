module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureFilterDistLe20
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs969.MeasureZmodNs50

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem zmod_nnreal_le_lem_3 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ) (C : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ (N₁ : ℕ) [NeZero N₁], ∃ R₀ : ℕ, ∀ v : AuxNs269,
      AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (AuxStruct302.aux_sym_8746 (w := w) (Γ := AuxStruct196 κ m → ZMod N₁) (m : ℝ≥0))) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨0, ?_⟩
  intro c _ w sc g _ ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 C h_step_40194 N₁ _
  have h_step_17854 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [h_step_40194.exp_fld_16]
    have := g.fld_2271
    positivity
  set L : ℝ := Real.log (Fintype.card (AuxStruct196 κ m → ZMod N₁)) with h_step_47527
  have h_step_14704 : 0 ≤ L := Real.log_natCast_nonneg _
  set σ : ℝ := 1 + L with h_step_55035
  have hσ : 1 ≤ σ := by linarith
  have h_step_26607 : L ≤ σ ^ 2 := by nlinarith
  set δ : ℝ := (sc.T)⁻¹ / (4 * ((m : ℝ) + 1)) with h_step_52427
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]
    have : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h_step_22640 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
    have : 0 ≤ Real.log (σ / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    positivity
  refine ⟨⌈(ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))))⌉₊, fun v => ?_⟩
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  intro X hX
  obtain ⟨y, hy, h_step_33282, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 (Z := X) hX.1 hσ hδ hδ₁ ((log_card_le_lem_38 hX.1).trans h_step_26607)
  refine ⟨aux_sym_4323 v • ((m : ℝ≥0) • y), ?_, ?_⟩
  · have h1 := (hy.range.smul (m : ℝ≥0)).smul (aux_sym_4323 v)
    refine aux_sym_740.mono h1 ?_
    rw [NNReal.coe_natCast, le_div_iff₀ hϖ]
    have hc := Nat.le_ceil ((ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))))
    have h_step_44362 : 0 ≤ (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) := mul_nonneg hm0 h_step_22640
    calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ
        ≤ 4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_19795 h_step_44362) hϖ.le
      _ = (ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))) := by ring
      _ ≤ _ := hc
  · show dist (aux_sym_4323 v • ((m : ℝ≥0) • y)) (aux_sym_4323 v • ((m : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X)) ≤ (sc.T)⁻¹
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem]
    have h_step_39971 : ((m : ℝ≥0) : ℝ) * dist y (aux_sym_9505 w.A.toAuxStruct53 X) ≤ (m : ℝ) * δ := by
      rw [NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left h_step_33282 hm0
    have h_step_44921 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
      rw [h_step_52427, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
      nlinarith
    calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * (((m : ℝ≥0) : ℝ) * dist y (aux_sym_9505 w.A.toAuxStruct53 X))
        ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul h_step_19795 (h_step_39971.trans h_step_44921) (by positivity) (by norm_num)
      _ = (sc.T)⁻¹ := by ring

end aux_sym_10207.Filter.AuxNs969.MeasureZmodNs50
