module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace CoreArithmeticNs1758

theorem core_arithmetic_prop_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : WittSubspaceAbstractNs p} (huv : u.IsAbsEqPred2 n v)
    (hvw : v.IsAbsEqPred2 n w) : u.IsAbsEqPred2 n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end CoreArithmeticNs1758

theorem core_arithmetic_eq_lem_18170 : CoreArithmeticNs1758 := by
  intro h_step_hyp_59918 h_step_hyp_13242 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_step_hyp_13242 p m w hw
  exact (h_step_hyp_59918 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (CoreArithmeticNs1758.core_arithmetic_prop_of_prime_lem_2 huw hc))

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
