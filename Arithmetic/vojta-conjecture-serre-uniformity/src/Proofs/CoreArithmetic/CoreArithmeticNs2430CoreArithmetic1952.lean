import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def coreArithmeticDef_1952 {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def WittSubspaceNs1046 : Prop := CoreArithmeticNs2248 → WittSubspaceNs702.WittSubspaceWittNs →
  IsPrimePrimeNePred fun {p} _ _ {_} {n} ζ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct8 ζ ξ κ → WittZmodStruct ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) →
      ∃ c, MvpolyPolyStruct304 ξ κ Z (1 : Matrix A A (WittSubspaceNs46 p)) α γ (coreArithmeticDef_1952 α γ j) F c

def WittSubspaceRuleNs6 : Prop := CoreArithmeticNs2248 →
  IsPrimePrimeNePred fun {p} _ _ {_} {n} ζ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct8 ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) →
      ∃ c, MvpolyPolyStruct304 ξ κ Z (1 : Matrix A A (WittSubspaceNs46 p)) α γ (coreArithmeticDef_1952 α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) (α γ : σ) (j : Fin n) (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)), α ≠ γ →
      MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ∃ c, MvpolyPolyStruct304 ξ κ Z w α γ (coreArithmeticDef_1952 α γ j) F c

def IsMatrixPrimeZmodExistsPred8 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (α γ : σ), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    (∀ (j : Fin n) (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)), ∃ c, MvpolyPolyStruct304 ξ κ Z w α γ (coreArithmeticDef_1952 α γ j) F c) →
    ∀ (e : σ × Fin n → ℝ≥0) (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)), (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      IsConvexMeasureLePred8 (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, MvpolyPolyStruct304 ξ κ Z w α γ e F c

def IsCoreArithmeticEqPred2682 : Prop := WittSubspaceNs1046 → WittSubspaceRuleNs6 → IsMatrixPrimeZmodExistsPred8 → IsMatrixZmodEqZeroPred

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
