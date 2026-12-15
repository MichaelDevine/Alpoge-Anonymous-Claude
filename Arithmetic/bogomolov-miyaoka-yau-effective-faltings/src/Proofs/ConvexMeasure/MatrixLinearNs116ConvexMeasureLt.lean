import Proofs.ConvexMeasure.ConvexMeasureNs1110ContDetNorm
import Proofs.ConvexMeasure.ConvexMeasureNs1110ConvexMeasureEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

theorem convex_measure_lt_lem_332 : IsPolynomialRingsEqPred114 := by
  intro sh _ X _ C k β e σ r hC h g hg
  have hρ : 0 < r / 2 := half_pos h.1
  have hρr : r / 2 ≤ r := half_le_self h.1.le
  have key := fun i => ConvexMeasureNs1110.deriv_norm_eq_of_diff_on_diff_lem (f := convexMeasureDef_864 (β i) (e i))
    (h := fun s => (g (σ i s) : ℝ≥0∞)) (PolynomialRingsNs84.norm_abs_ne_zero_lem_4 (e i) (r / 2))
    (fun s hs => (PolynomialRingsNs84.diff_prop_lem_36 _ _ hs.1).differentiableWithinAt)
    (fun s hs => PolynomialRingsNs84.deriv_ne_zero_lem_60 _ (h.2.2.1 i).1 hs.1)
    (ENNReal.continuous_coe.comp_continuousOn (hg.comp ((h.2.2.1 i).2.2.1.mono (PolynomialRingsNs84.diff_ne_zero_lem_2 _ hρr))
      fun s hs => ((h.2.2.1 i).2.2.2 s (PolynomialRingsNs84.diff_ne_zero_lem_2 _ hρr hs)).1))
  have hm := (PolynomialRingsNs84.mvpoly_poly_norm_eq_zero_lem C.Δ (r / 2)).measurableSet
  rw [ConvexMeasureNs1110.convex_measure_eq_of_sum_integral_lem, ← lintegral_add_compl _ hm, ← lintegral_indicator hm, ENNReal.add_lt_top,
    and_iff_left (ConvexMeasureNs1110.convex_measure_lt_of_cont_sum_lem sh hC hρ hg),
    lintegral_congr (ConvexMeasureNs1110.convex_measure_prop_of_sum_lem_62 h hρ hρr fun x => g x),
    lintegral_finsetSum _ fun i _ => (key i).1, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_const, fun i => (key i).2]

end Arithmetic2.MilnorWood.MatrixLinearNs116
