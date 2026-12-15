module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart11
public import Proofs.CoreArithmetic.FieldMatrix8
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart79

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

theorem core_arithmetic_eq_lem_15302 : ∃ A : MatrixLinearNs110, IsPrimeMemPred4 A ∧ Field.IsMatrixPrimeEqPred4 A := by
  obtain ⟨m⟩ := core_arithmetic_eq_lem_15056
  obtain ⟨m'⟩ := m.convexMeasureDef_792.polynomial_rings_exists_of_matrix_lem
  obtain ⟨P⟩ := m'.convex_measure_eq_lem_3538
  obtain ⟨Z⟩ := P.convex_measure_eq_lem_7066
  obtain ⟨A, h1, h2⟩ := Z.matrix_prime_mem_lem
  exact ⟨A, h1, fun P _ _ _ _ t S => h2 P t S⟩

end AnalyticZeroFree
