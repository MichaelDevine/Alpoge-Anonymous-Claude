module

public import Proofs.ConvexMeasure.ConvexMeasureNs2110ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2222

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_2032 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {m : ℕ} (D : ConvexMeasureNs2026.Data2 w.A.M m) (R : ℕ) (hR : ∀ u, D.R u = R)
    (X : Fin m → w.A.M.F) (t : Fin m → ℝ≥0) (ht : ∀ u, 1 ≤ t u) (ρ B o : Fin m → ℝ)
    (hX : ∀ u, w.ConvexMeasureNs14 (X u) (ρ u) (B u) (o u)) (h_card_lt_hyp : ∀ u, t u * (ρ u + o u) + 4 ≤ R)
    (hz : ∀ u, D.z u = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t u • X u)) :
    ∃ D' : ConvexMeasureNs2026.Data2 w.A.M m, D'.g = D.g ∧ D'.R = D.R ∧ (∀ u, w.A.ConvexMeasureReductionNs2 (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ t u * B u) ∧ (∀ u, dist (D'.z u) (t u • X u) ≤ t u * o u + 4) ∧
      ∀ p : ℚ × ℚ, p ≠ 0 → dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ u, (3 * (t u * o u) + 10) := by
  have hs := fun u => ConvexMeasureNs2110.core_arithmetic_eq_of_zmod_lem_208 (hX u) (ht u) (h_card_lt_hyp u)
  choose z hzI h_step_hyp_12176 h_step_hyp_12788 h_diff_hyp_86 hzi using hs
  have hint : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (z u) (D.R u) := fun u => by rw [hR u]; exact hzI u
  let D' : ConvexMeasureNs2026.Data2 w.A.M m := ⟨D.g, D.det, D.IsMatrixLePred24, z, D.R, hint⟩
  have hg : D.g = D'.g := rfl
  refine ⟨D', rfl, rfl, h_step_hyp_12176, h_step_hyp_12788, h_diff_hyp_86, ?_⟩
  intro p hp
  refine (ConvexMeasureNs2026.sum_le_lem_754 D D' hg p hp).trans (Finset.sum_le_sum fun u _ => ?_)
  show dist (D.z u) (z u) ≤ _
  rw [hz u, dist_comm]
  exact hzi u

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2222
