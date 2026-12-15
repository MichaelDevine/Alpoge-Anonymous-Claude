import Proofs.CoreArithmetic.Frames2Matrix414
import Proofs.WittSubspace.Frames2WittSubspaceNs1136

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

def CoreArithmeticNs260 : Prop := IsPrimePrimeNePred fun ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ → ∀ l, MatrixSumZmodStruct6 ξ l → MatrixSumZmodStruct2 ξ l

def WittSubspaceNs866 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ →
  ∀ κ₁ l, ZmodZmodStruct ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → towerBound → ZMod (p ^ n)) (V : B → towerBound → ZMod (p ^ n)),
    MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) → MatrixLinearNs1134 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, IsZmodPropPred24 ζ ξ (Sum.elim Z V) (.inr b) N ∧ IsZmodPropPred24 ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : MatrixLinearNs370.AlgClosureLoc6 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (matrixDef_822 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (matrixDef_822 b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(MatrixLinearNs370.H fun ω => Z k ω - Z' k ω)

def IsCoreArithmeticEqPred2298 : Prop := CoreArithmeticNs2248 → WittSubspaceWittNs8 → WittSubspaceNs544 → IsWittSubspaceEqPred1508 → IsCoreArithmeticEqPred2970 → IsCoreArithmeticEqPred1384 →
  WittSubspaceNs866 → IsPrimePrimeNePred fun ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ →
  ∀ κ₁ l, ZmodZmodStruct ζ κ κ₁ l → MatrixSumZmodStruct6 ξ l

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
