module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart19
public import Proofs.TensorLiouville.PlacedTensorLiouvilleAbsSumLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem ConvexMeasureNs1644.convex_measure_eq_lem_7066 (P : ConvexMeasureNs1644) : Nonempty Full := by
  obtain ⟨W, hW, pow⟩ := prime_le_lem_26
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.convex_measure_exists_lem_418 W (hyperfilter ℕ)
  have h := hl.convex_measure_eq_lem_1852 h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.core_arithmetic_exists_of_abs_lem convex_measure_eq_lem_7592
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.sum_prod_mem_of_mvpoly_poly_lem h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.convex_measure_eq_lem_3520 h𝒰 hW r⟩,
    hl.mvpoly_poly_abs_eq_lem h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end PlacedTensorLiouville
