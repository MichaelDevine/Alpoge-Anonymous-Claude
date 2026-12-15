module

public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

def MatrixZmodStruct6 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a b,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def MatrixZmodStruct12 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
    (t : ℝ≥0) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a

def MatrixSumZmodStruct (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a b, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b y

def IsMatrixZmodEqZeroPred2 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) (i : τ ↪ σ) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def ConvexMeasureNs1274 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → PolynomialRingsNs74 (ξ Z w a)

def MatrixZmodStruct16 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a
    (u : σ → WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def ConvexMeasureNs1456 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a (α γ : σ) (i : ℕ) (χ : WittSubspaceNs46 p), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittSubspaceNs46 p) ^ i * χ) • w γ)) a = ξ Z w a

def MatrixSumZmodStruct6 (ξ : MatrixZmodStruct10 W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → towerBound → ZMod (p ^ n)) (v : Matrix Unit A (WittSubspaceNs46 p)) (j : Fin n),
    MatrixLinearNs1134 (fun ω α => Z α ω) → MatrixLinearNs1134 (fun ω α => Z' α ω) → IsFrame v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω)

def matrixDef_822 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : MatrixLinearNs370.AlgClosureLoc6 p) :
    Matrix Unit (A ⊕ B) (WittSubspaceNs46 p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t else 0

def ConvexMeasureNs1152 (ξ : MatrixZmodStruct10 W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittSubspaceNs46 p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → towerBound → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittSubspaceNs46 p)) (a : ∀ i, τ i × Fin n → ℝ≥0), MatrixLinearNs1134 (fun ω α => Z α ω) → (∀ i, IsFrame (L i)) →
    ∃ E : B → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (hΨ : ConvexMeasureNs826.ConvexMeasureNs748 Ψ),
        (∀ y, artin_galois_eq_lem_1890 hΦ (artin_galois_eq_lem_1890 hΨ y) = y) ∧ ∀ i, MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
