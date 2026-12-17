module
public import Proofs.Measure.MeasureZmodLog26
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasurableMeasureZmodMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs214

theorem nnreal_lem_26 {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_3513 β r : ℝ≥0)⁻¹) •
        aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0) (MeasureZmodNs58.aux_sym_3884 h η β r h_step_51540) α =
      Real.toNNReal (aux_sym_9400 h) • nnrealDef_146 (aux_sym_637 β r) ((h_step_51540 α).aux_sym_3831 h η) (aux_sym_2427.aux_sym_3831 (fun j k => (r : ℝ≥0) * h_step_51540 α j k) h η) := by
  have hρ : (aux_sym_3513 β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast (show aux_sym_3513 β r ≠ 0 by omega)
  have hc : Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r) * (aux_sym_3513 β r : ℝ≥0)⁻¹ = Real.toNNReal (aux_sym_9400 h) := by
    rw [mul_comm (aux_sym_9400 h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((aux_sym_637 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ aux_sym_637 β r := Nat.lt_succ_iff.mp l.isLt
  simp only [aux_sym_86.nnrealDef_5, MeasureZmodNs58.aux_sym_3884, MeasureZmodNs58.nnrealDef_61, aux_sym_2427.aux_sym_3831, AuxNs214.nnrealDef_146, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((aux_sym_637 β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((aux_sym_637 β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end aux_sym_10207.AuxNs200.AuxNs1915
