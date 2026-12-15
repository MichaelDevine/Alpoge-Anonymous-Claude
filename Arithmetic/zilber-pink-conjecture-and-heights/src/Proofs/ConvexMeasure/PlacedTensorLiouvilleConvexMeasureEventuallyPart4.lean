module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemCoprimePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem convex_measure_eventually_lem_140 : ∀ᶠ C in atTop, d.IsLogPrimeCoprimeExistsPred4 C := by
  obtain ⟨C₀, artinGaloisDef_1432, h₀⟩ := (d.convex_measure_eventually_lem_88.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨MatrixLinearNs110.convex_measure_prop_lem_1248 E.toData2 E.fin (CombinatoricsGraphSumsNs.prime_ne_zero_of_coprime_lem ℚ hp),
    CombinatoricsGraphSumsNs.log_prime_le_of_coprime_lem_2 d E h₀ artinGaloisDef_1432 hC hp⟩

end ConvexMeasureNs62
end PlacedTensorLiouville
