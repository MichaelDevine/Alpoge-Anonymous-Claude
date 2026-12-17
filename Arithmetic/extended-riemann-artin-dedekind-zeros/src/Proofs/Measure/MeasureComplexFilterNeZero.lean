module

public import Proofs.Measure.MeasureIntegrableIntegralLt6
public import Proofs.Measure.MeasureTendstoEventuallyLe8
public import Proofs.Measure.MeasurableMeasureIntegrable103
public import Proofs.Measure.MeasureIntegrableIntegral88

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem complex_ne_zero_lem_80 {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact complex_ne_zero_lem_81 (by linarith) (by                  linarith)

end aux_sym_9833
