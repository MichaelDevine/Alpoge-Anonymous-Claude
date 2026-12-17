module
public import Proofs.General.LogLe73
public import Proofs.General.AuxLeLemmas176
public import Proofs.General.Nnreal47
public import Proofs.Measure.MeasureLogSqrt24

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_sym_7357.aux_lem_11136 (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL : ℝ) (i : ℕ) (μ : ℝ) :
    aux_sym_7357.auxDef_1801 j de e aux_sym_826 aux_sym_9436 h_step_23122 h_step_731 h_step_53533 lL i μ =
      max (min (4 * max (AuxNs5789.aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436 μ) e ((4 * j + 2) ^ 3) i - AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * AuxNs5789.aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731 μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * AuxNs5789.aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 := by
  unfold aux_sym_7357.auxDef_1801
  set x := AuxNs5789.aux_sym_338 (aux_sym_7357.aux_sym_5421 aux_sym_826 aux_sym_9436 μ) e ((4 * j + 2) ^ 3) i - AuxNs5789.aux_sym_338 1 0 ((4 * j + 2) ^ 3) j with h_step_5469
  set B := min (20 / de * AuxNs5789.aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_23122 h_step_731 μ) e ((4 * j + 2) ^ 3) i) 1 with h_step_18648
  set C := min (20 / de * AuxNs5789.aux_sym_338 (aux_sym_7357.aux_sym_5421 h_step_53533 lL μ) e ((4 * j + 2) ^ 3) i) 1 with h_step_29206
  have hB : B ≤ 1 := min_le_right _ _
  have hC : C ≤ 1 := min_le_right _ _
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * max x 0) 1 ≤ 0 := by
      rw [max_eq_right hx.le]
      simp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end aux_sym_9833
