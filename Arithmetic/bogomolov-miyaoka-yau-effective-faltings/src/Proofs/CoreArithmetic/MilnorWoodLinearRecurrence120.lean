import Proofs.CoreArithmetic.WittSubspaceWeightsNs4CoreArithmetic2590
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart3

namespace Arithmetic2.MilnorWood

theorem linearRecurrenceDef_120 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) : FinPlaceDiscrFinrankStruct4 g s (1 / (s + 1)) (nestedBound 22 s + 4 * s) :=
  WittSubspaceWeightsNs4.core_arithmetic_prop_lem_2590.top Genus.PolynomialRingsNs50.card_le_lem_4 g s _ _ pos (core_arithmetic_eq_lem_2894.2 s g pos le)

end Arithmetic2.MilnorWood
