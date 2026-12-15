import Proofs.WittSubspace.Frames2MatrixZmodStruct6

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

def matrixDef_414 {A : Type} (r : A → WittSubspaceNs46 p) : Matrix Unit A (WittSubspaceNs46 p) := Matrix.of fun _ => r

def coreArithmeticDef_1136 (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def ZmodStruct48 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (V : towerBound → ZMod (p ^ n)) (v : A → WittSubspaceNs46 p)
    (j : Fin n), MatrixLinearNs1134 (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → IsFrame (matrixDef_414 v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (matrixDef_414 (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (matrixDef_414 (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (matrixDef_414 (Sum.elim 0 1)) (Pi.single ((), coreArithmeticDef_1136 j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (matrixDef_414 (Sum.elim ((p : WittSubspaceNs46 p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), coreArithmeticDef_1136 j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (matrixDef_414 (Sum.elim 0 1)) (Pi.single ((), coreArithmeticDef_1136 j) 1)

def ZmodStruct40 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → towerBound → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) →
    norm_integral_eq_of_measurable_lem (((N + 1 : ℕ) : ℝ≥0)⁻¹ • abs_eq_zero_lem_246 (fun s => if h : s < N + 1 then
            ξ (Sum.elim Z V) (matrixDef_414 (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      norm_integral_eq_of_measurable_lem (ξ (Sum.elim Z V) (matrixDef_414 (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def IsCoreArithmeticEqPred2970 : Prop := CoreArithmeticNs2248 → IsPrimePrimeNePred fun ζ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct8 ζ ξ κ → ZmodStruct48 ξ

def IsCoreArithmeticEqPred1384 : Prop := IsPrimePrimeNePred fun ζ ξ κ => MatrixSumZmodStruct8 ζ ξ κ → ZmodStruct40 ξ

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
