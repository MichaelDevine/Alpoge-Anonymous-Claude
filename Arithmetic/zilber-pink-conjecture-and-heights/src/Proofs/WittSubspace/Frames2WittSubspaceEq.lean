import Proofs.WittSubspace.Frames2MatrixZmodStruct6

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

def IsWittSubspaceEqPred638 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → MatrixZmodStruct6 ξ ∧ MatrixZmodStruct12 ξ

def CoreArithmeticNs1820 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct ξ κ

def CoreArithmeticNs3982 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → IsMatrixZmodEqZeroPred2 ξ

def ConvexMeasureNs1516 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → ConvexMeasureNs1274 ξ

def WittSubspaceNs986 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittSubspaceNs46 p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)),
      MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) a = ξ Z w a

def WittSubspaceNs888 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ),
    MatrixLinearNs1134 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p)) a = ζ E a

def IsMatrixZmodDvdPred : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (u : σ → WittSubspaceNs46 p),
    MatrixLinearNs1134 (fun ω α => E α ω) → (∀ α, (p : WittSubspaceNs46 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def WittSubspaceNs530 : Prop := CoreArithmeticNs2248 → WittSubspaceNs986 → WittSubspaceNs888 → IsMatrixZmodDvdPred →
  IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → MatrixZmodStruct16 ξ

def WittSubspaceRuleNs4 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun {p} _ _ _ {n} ζ ξ _ => IsMatrixZmodExistsPred6 ξ → MatrixZmodStruct16 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : WittSubspaceNs46 p), α ≠ γ →
    MatrixLinearNs1134 (fun ω α => E α ω) → (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittSubspaceNs46 p)).updateRow α (Pi.single α (1 : WittSubspaceNs46 p) + ((p : WittSubspaceNs46 p) ^ i * χ) • (Pi.single γ (1 : WittSubspaceNs46 p) : σ → WittSubspaceNs46 p))) a = ζ E a

def MatrixLinearNs1256 : Prop := CoreArithmeticNs2248 → WittSubspaceNs986 → WittSubspaceRuleNs4 → IsPrimePrimeNePred fun _ ξ _ => IsMatrixZmodExistsPred6 ξ → MatrixZmodStruct16 ξ →
  ConvexMeasureNs1456 ξ

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
