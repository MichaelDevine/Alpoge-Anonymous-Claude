module

public import Proofs.ConvexMeasure.AnalyticZeroFreeAnalyticAbsLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEventually
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure550
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureRiemann

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem riemann_zeta_ne_zero_lem_8 {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact riemann_zeta_ne_zero_lem_10 (by linarith) (by                  linarith)

end AnalyticZeroFree
