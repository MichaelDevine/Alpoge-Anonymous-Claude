import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart21
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart29
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExistsPart2
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart4

namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights.CoreArithmeticNs3868

theorem computable_le_lem_28 : (IsMvpolyPolyMatrixExistsPred164 coreArithmeticDef_1608 ∧ IsMvpolyPolyMatrixEqZeroPred6 coreArithmeticDef_644 ∧
      IsPolynomialRingsLtPred38 coreArithmeticDef_1674 coreArithmeticDef_2858) ∧
    (Computable coreArithmeticDef_1608 ∧ (Computable fun x : ℕ × ℕ × ℕ => coreArithmeticDef_644 x.1 x.2.1 x.2.2) ∧
      Computable coreArithmeticDef_1674 ∧ Computable₂ coreArithmeticDef_2858) ∧
    ∀ r, 5 ≤ r → (∀ g, coreArithmeticDef_1608 g ≤ ack r (g + 5)) ∧ (∀ g N k, coreArithmeticDef_644 g N k ≤ ack r (g + N + k + 5)) ∧
      (∀ g, coreArithmeticDef_1674 g ≤ ack r (g + 5)) ∧ ∀ g M, coreArithmeticDef_2858 g M ≤ ack r (g + M + 5) :=
  ⟨⟨core_arithmetic_eq_lem_3438, polynomial_rings_eq_lem_5346, polynomial_rings_prop_lem_826⟩, computable_eq_lem_1156,
    fun _ => core_arithmetic_le_lem_782⟩

end CoreArithmeticNs2522
