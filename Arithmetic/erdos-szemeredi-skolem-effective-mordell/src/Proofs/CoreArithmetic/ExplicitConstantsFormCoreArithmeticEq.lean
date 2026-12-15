import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart5
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.WittSubspace.WittSubspaceNs746Abs554
import Proofs.AbelianHeights.SumProductEqPrimeSpectrum

namespace Corollaries.SumProduct.ExplicitConstantsForm
open Arithmetic2.V.EffectiveForm AbcStatement

theorem core_arithmetic_eq_lem_2698 : IsPrimeSpectrumLogHeightFinrankNeZeroPred fun g => tower 5 (10 ^ 8 * (g + 1) ^ 3) :=
  mvpoly_poly_eq_lem_1682 combinatorics_graph_eq_lem_6106 _ (Corollaries.WittSubspaceNs746.card_le_lem_194 combinatorics_graph_eq_lem_6106 _ Arithmetic2.V.SharpForm.core_arithmetic_eq_lem_7970.1)

end Corollaries.SumProduct.ExplicitConstantsForm
