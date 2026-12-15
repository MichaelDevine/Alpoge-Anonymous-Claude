module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumProdMemPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem ConvexMeasureNs2058.convex_measure_eq_lem_3538 (m : ConvexMeasureNs2058 CombinatoricsGraphNs16) : Nonempty ConvexMeasureNs1644 :=
  let ⟨J, Δ, matrix_eq_zero_lem_168, h⟩ := m.convex_measure_exists_lem_234
  let ⟨M, F, r, gen⟩ := h.core_arithmetic_exists_of_abs_lem convex_measure_eq_lem_7592
  ⟨⟨J, Δ, M, F, h, r, gen, matrix_eq_zero_lem_168.sum_prod_mem_of_mvpoly_poly_lem h r, matrix_eq_zero_lem_168.add h r, matrix_eq_zero_lem_168.lift h r, matrix_eq_zero_lem_168.convex_measure_eq_lem_3520 h r⟩⟩
end PlacedTensorLiouville
