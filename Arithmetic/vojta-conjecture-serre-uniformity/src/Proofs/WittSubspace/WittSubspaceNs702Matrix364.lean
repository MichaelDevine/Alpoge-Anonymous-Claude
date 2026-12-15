import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceRule
import Proofs.WittSubspace.WittSubspaceNs702WittTeichmullerPrime

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

def matrixDef_364 {A : Type} (r : A → WittSubspaceNs46 p) : Matrix Unit A (WittSubspaceNs46 p) := Matrix.of fun _ => r

def wittTeichmullerSumDef {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → AlgClosureLoc6 p) : A → WittSubspaceNs46 p :=
  ∑ l, Pi.single (k l) ((p : WittSubspaceNs46 p) ^ c l * WittVector.teichmuller p (t l))

def zmodDef_390 (ξ : MatrixZmodStruct10 W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → towerBound → ZMod (p ^ n)) (V : N × L → towerBound → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → AlgClosureLoc6 p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (matrixDef_364 (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun l => ξ (Sum.elim Z V)
      (matrixDef_364 (Sum.elim (Pi.single (k l) ((p : WittSubspaceNs46 p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def WittSubspaceFramesNs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → towerBound → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → AlgClosureLoc6 p) (j : Fin n),
      MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) → IsFrame (matrixDef_364 (wittTeichmullerSumDef k c t)) →
      dist (ξ Z (matrixDef_364 (wittTeichmullerSumDef k c t)) (Pi.single ((), j) 1))
          (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • zmodDef_390 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def IsWittSubspaceEqPred926 : Prop := IsWittTeichmullerPrimeExistsPred2 → WittSubspaceFramesNs → WittSubspaceRuleNs2 →
  IsPrimePropPred6 fun S U lam m => IsMatrixZmodLtPred S U lam m MatrixStruct46 → IsMatrixZmodLtPred S U lam m fun _ => True

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
