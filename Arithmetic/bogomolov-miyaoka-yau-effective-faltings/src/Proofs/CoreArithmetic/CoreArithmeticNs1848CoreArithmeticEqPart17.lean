import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_24718 : IsCoreArithmeticEqPred1708 := by
  intro A hA G' hG'
  exact Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_884.combinatorics_graph_eq_lem_5172 A G'
    ⟨hA.1, fun b => (hA.1.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b).trans (hG' b)⟩

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
