module

public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureZmodFilter46

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureLogNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

variable {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem log_of_prod_lem {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) (v : AuxNs269) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q']
    {Y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q)} {R D o σ : ℝ} (hr1 : 1 ≤ r) (hσ : 1 ≤ σ) (h_step_13932 : σ ≤ S₁)
    (hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (q : ℝ)) ≤ σ ^ 2) (h_step_42511 : (aux_sym_3513 β r : ℝ) ≤ S₁) (hRS : R ≤ S₁)
    (hR : (aux_sym_3513 β r : ℝ) * R + 20 * ((aux_sym_3513 β r : ℝ) + 1) * σ * (1 + Real.log (σ / δ)) + (aux_sym_3513 β r : ℝ) + 3 ≤ S₁)
    (hD : (aux_sym_3513 β r : ℝ) * D + ((aux_sym_3513 β r : ℝ) + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : AuxNs243 Y R D o) :
    AuxNs243 (aux_sym_9018 (β := β) v q' Y) (R + 40 * σ * (1 + Real.log (σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S)
      (o + 6 * δ) := by
  have hδ1 : δ ≤ 1 := hr.fld_2776
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by have := hr.fld_2679; positivity) hr.fld_1423
  have hS0 : (0 : ℝ) ≤ S / 10 ^ 9 := by have := hr.fld_1307; positivity
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.fld_1307])
  have hK : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_43297 : (aux_sym_3513 β r : ℝ) = (aux_sym_637 β r : ℝ) + 2 * r := by simp [aux_sym_3513]
  have h_step_39528 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_step_23892 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  rw [h_step_43297] at h_step_42511 hR hD
  have h_step_22640 : (0 : ℝ) < (aux_sym_637 β r : ℝ) + 2 * r := by linarith
  have hL : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ aux_sym_6035]; linarith)
  have hX : 0 ≤ σ * (1 + Real.log (σ / δ)) := by positivity
  have h_step_51941 : 0 ≤ (r : ℝ) * (S₁ ^ 6 * Real.log S) := mul_nonneg (by linarith) hK
  have h1 := aux_lem_31831 hr (aux_sym_3513 β r : ℝ≥0) (by simpa [h_step_43297] using h_step_42511) hRS (by
      rcases le_or_gt 0 D with hD0 | hD0
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 2 * r - 1) hD0,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 2 * r + 3) hK]
      · linarith) h
  simp only [NNReal.coe_natCast] at h1
  rw [h_step_43297] at h1
  have h2 := aux_sym_10207.aux_sym_86.log_lem_4 (q' := fun _ : aux_sym_4585 Φ β r => q') hr v (2 * r : ℝ≥0)
    (by push_cast; linarith) hσ h_step_13932 hH (by push_cast; nlinarith) (by push_cast; nlinarith) h1
  push_cast at h2
  have h3 := aux_lem_31831 hr ((aux_sym_3513 β r : ℝ≥0)⁻¹) (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      rw [h_step_43297]
      have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 2 * r by linarith)
      linarith [hr.fld_2679]) (by nlinarith) (by nlinarith) h2
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h3
  rw [h_step_43297] at h3
  refine aux_lem_32701 h3 ?_ ?_ ?_
  · have key : ((aux_sym_637 β r : ℝ) + 2 * r) * R + δ + 20 * ((aux_sym_637 β r : ℝ) + 2 * r + 1) * σ * (1 + Real.log (σ / δ)) +
        (aux_sym_637 β r : ℝ) + 2 ≤ ((aux_sym_637 β r : ℝ) + 2 * r) * (R + 40 * σ * (1 + Real.log (σ / δ)) + 4 - δ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 2 * r - 1) hX,
        mul_le_mul_of_nonneg_right hδ1 h_step_22640.le]
    have := (inv_mul_le_iff₀ h_step_22640).2 key
    nlinarith
  · have key : ((aux_sym_637 β r : ℝ) + 2 * r) * D + S₁ ^ 6 * Real.log S + ((aux_sym_637 β r : ℝ) + 2) * (S₁ ^ 6 * Real.log S) ≤
        ((aux_sym_637 β r : ℝ) + 2 * r) * (D + 2 * (S₁ ^ 6 * Real.log S)) := by
      nlinarith [mul_nonneg h_step_23892 hK]
    have := (inv_mul_le_iff₀ h_step_22640).2 key
    nlinarith
  · have key : ((aux_sym_637 β r : ℝ) + 2 * r) * o + δ + (2 * ((aux_sym_637 β r : ℝ) + 2 * r) + (aux_sym_637 β r : ℝ) + 3) * δ ≤
        ((aux_sym_637 β r : ℝ) + 2 * r) * (o + 5 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 h_step_22640.le, mul_nonneg h_step_23892 aux_sym_6035.le]
    have := (inv_mul_le_iff₀ h_step_22640).2 key
    nlinarith

end aux_sym_10207.AuxNs200.MeasureLogNs3
