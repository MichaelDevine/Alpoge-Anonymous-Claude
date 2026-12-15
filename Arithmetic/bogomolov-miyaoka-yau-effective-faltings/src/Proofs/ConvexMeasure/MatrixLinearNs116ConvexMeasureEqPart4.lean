import Proofs.ConvexMeasure.ConvexMeasureNs1764ExpLe170
import Proofs.PolynomialRings.ConvexMeasureNs1764PolyLogNorm

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

open ConvexMeasureNs1764 PolynomialRingsNs84 in
theorem convex_measure_eq_lem_3196 : IsPolynomialRingsEqPred1384 := by
  intro sh X _ C k β e σ r hC h
  refine ⟨fun φ a hφ ha => ?_, fun b hb => sum_eq_of_mvpoly_poly_lem_12 sh hC h hb⟩
  have IsConvexMeasureExistsPred82 := mvpoly_poly_abs_eq_zero_lem_2 hC.1
  have hβ : ∀ i b, β i = some b → b ∈ IsConvexMeasureExistsPred82.toFinset := fun i b hb => IsConvexMeasureExistsPred82.mem_toFinset.2 ((h.2.2.1 i).2.1 b hb)
  let A : ℂ →₀ ℝ := Finsupp.onFinset IsConvexMeasureExistsPred82.toFinset (fun b => ∑ i with β i = some b, a i) fun b hb =>
    let ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    hβ i b (Finset.mem_filter.1 hi).2
  have hs : -∑ i, a i + (A.sum fun _ r => r) = -∑ i with β i = none, a i := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.insertNone IsConvexMeasureExistsPred82.toFinset) (g := β)
      (fun i _ => Finset.mem_insertNone.2 (hβ i)) a
    rw [Finset.sum_insertNone] at h1
    rw [Finsupp.onFinset_sum _ fun _ => rfl, ← h1]
    ring
  obtain ⟨c, hc⟩ := log_norm_exists_of_compact_lem A (-∑ i, a i) IsConvexMeasureExistsPred82
    (fun b hb => IsConvexMeasureExistsPred82.mem_toFinset.1 (Finsupp.support_onFinset_subset hb))
    (F := fun z => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => z), φ x)
    (fun K hK hd => abs_sum_exists_of_mvpoly_poly_lem sh hC hK (fun z hz h0 => disjoint_left.1 hd hz h0) hφ)
    (fun b hb => by
      simpa only [convexMeasureDef_864, pow_one, Option.elim_some, A, Finsupp.onFinset_apply] using
        log_norm_eventually_of_mvpoly_poly_lem h ha (b := some b) fun c hc => Option.some.inj hc ▸ hb)
    (by
      simpa only [convexMeasureDef_864, pow_one, Option.elim_none, hs, neg_mul, ← sub_eq_add_neg] using
        log_norm_eventually_of_mvpoly_poly_lem h ha (b := none) fun c hc => nomatch hc)
  refine ⟨A, c, fun s hs _ => ?_⟩
  have h1 := hc (s 0) fun h0 => hs (mvpoly_poly_abs_ne_zero_lem_20 s ▸ h0)
  rwa [mvpoly_poly_abs_ne_zero_lem_20, ← euclid_norm_eq_lem_4] at h1

end Arithmetic2.MilnorWood.MatrixLinearNs116
