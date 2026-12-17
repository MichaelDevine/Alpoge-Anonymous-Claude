module
public import Proofs.Measure.MeasureGaloisNumberFieldLe397
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Topology.EventuallyFilterDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsRat.aux_sym_7795 {w : AuxNs1686 L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := by
  exact hy.smul ξ

theorem aux_lem_32095 {w : AuxNs1686 L} {z : w.W.M.F} {R' : ℝ} (h : auxDef_4865 z 1 R') : aux_sym_10033.AuxNs2652 z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem dist_le_lem_293 (w : AuxNs1686 L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.AuxNs1526 z ∧ aux_sym_10033.AuxNs2652 z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.aux_sym_181| ≤ 2 ∧
      w.aux_decl_136 z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have h_step_17229 : (0 : ℝ) ≤ l := by linarith
  have h_step_12408 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 := hy.range.1
    have h2 := hy.range.2 (-R) (by linarith)
    rw [h1] at h2
    have h3 := congrArg (aux_sym_3844.aux_sym_6360 (M := w.W.M)) h2
    rw [aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_lem_930, w.W.mass] at h3
    simp at h3
  have hy' := IsRat.aux_sym_7795 hy l.toNNReal
  rw [Real.coe_toNNReal _ h_step_17229] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_step_47938, -⟩ := dist_le_lem_76 w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, aux_lem_32095 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg h_step_17229 h_step_12408
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end aux_sym_9833.Field.AuxNs305
