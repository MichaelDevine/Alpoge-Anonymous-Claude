module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem convex_measure_eq_lem_3736 {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (η : ℝ)
    (φ : G → ℕ → ℕ → ℕ → ℝ) (convexMeasureDef_462 : ι → G) (num start : ι → ℕ) :
    supp_subset_lem_56 η φ (fun k => convexMeasureDef_462 (e k)) (fun k => num (e k)) (fun k => start (e k)) =
      supp_subset_lem_56 η φ convexMeasureDef_462 num start := by
  classical
  funext τ u
  unfold supp_subset_lem_56
  rw [Finset.sum_filter, Finset.sum_filter]
  convert Equiv.sum_comp e (fun i => if convexMeasureDef_462 i = τ then
    coreArithmeticDef_2130 η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0) using 1

end ArtinDedekindLSeries.ConvexMeasureNs374
