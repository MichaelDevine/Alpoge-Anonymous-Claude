module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart64
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendstoLogEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleHelpersConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart4
import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSumPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphLe

@[expose] public section

open Filter
namespace PlacedTensorLiouville.ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem core_arithmetic_eventually_lem_130 : ∃ C, d.IsLogLePred30 C := by
  have h : ∀ᶠ C in atTop, d.IsLogLePred30 C := by
    filter_upwards [eventually_ge_atTop 0, d.convex_measure_eventually_lem_148, d.expDef_50, d.convex_measure_eventually_lem_82,
      d.witt_subspace_eventually_lem_4, d.witt_subspace_eventually_lem_14, d.convex_measure_eventually_lem_76, d.convex_measure_eventually_lem_140, d.convex_measure_eventually_lem_158,
      d.convex_measure_eventually_lem_28] with C h0 hp hb core_arithmetic_eq_lem_3266 hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, core_arithmetic_eq_lem_3266, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end PlacedTensorLiouville.ConvexMeasureNs62
