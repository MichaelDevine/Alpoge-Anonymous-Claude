module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart8
public import Proofs.TensorLiouville.PlacedTensorLiouvilleAbsSumLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem ConvexMeasureNs1644.convex_measure_eq_lem_7066 (P : ConvexMeasureNs1644) : Nonempty Full := by
  obtain ⟨W, hW, abs_le_lem_984⟩ := prime_le_lem_26
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.convex_measure_exists_lem_418 W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.convex_measure_eq_lem_1852 h hW).core_arithmetic_exists_of_abs_lem convex_measure_eq_lem_7592
  obtain ⟨h_step_hyp_11276, h_step_hyp_52758⟩ := abs_le_lem_984 P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.convex_measure_eq_lem_1852 h hW, r, gen, hl.sum_prod_mem_of_mvpoly_poly_lem h hW r, hl.add h hW r, hl.lift h hW r,
    hl.convex_measure_eq_lem_3520 h hW r⟩, hl.mvpoly_poly_abs_eq_lem h hW r, h_step_hyp_11276, h_step_hyp_52758⟩⟩
end PlacedTensorLiouville
