module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart17
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendstoLogEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart9
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventually
import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart2

@[expose] public section

open Filter
namespace PlacedTensorLiouville.ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem core_arithmetic_eventually_lem_130 : ∃ C, d.IsLogLePred30 C := by
  have h : ∀ᶠ C in atTop, d.IsLogLePred30 C := by
    filter_upwards [eventually_ge_atTop 0, d.convex_measure_eventually_lem_148, d.expDef_50, d.convex_measure_eventually_lem_82, d.witt_subspace_eventually_lem_4, d.witt_subspace_eventually_lem_14, d.convex_measure_eventually_lem_76, d.convex_measure_eventually_lem_140,
      d.convex_measure_eventually_lem_158, d.convex_measure_eventually_lem_28] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end PlacedTensorLiouville.ConvexMeasureNs62
