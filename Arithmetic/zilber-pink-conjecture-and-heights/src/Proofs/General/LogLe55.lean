module

public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Matrix.MatrixLogFinsetLe4

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279

theorem log_le_lem_620 (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end aux_sym_9833.AuxNs263
