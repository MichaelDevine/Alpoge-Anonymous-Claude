module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart4
public import Proofs.WittSubspace.MatrixLinearNs1650ZmodZmod172Part2
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208Part2
public import Proofs.WittSubspace.WittSubspaceNs408WittSubspaceNs46
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 CoreArithmeticNs168 MatrixLinearExpansionNs convexMeasureDef_274)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def MatrixZmodStruct10 (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → towerBound → ZMod (p ^ n)) → Matrix σ A (WittSubspaceNs46 p) → (σ × Fin n → ℝ≥0) → W.M.F

def IsFrame {A σ : Type} (w : Matrix σ A (WittSubspaceNs46 p)) : Prop :=
  LinearIndependent (MatrixLinearNs370.AlgClosureLoc6 p) fun α l => (w α l).coeff 0

def matrixMatrixDef_234 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittSubspaceNs46 p) (w : Matrix σ A (WittSubspaceNs46 p)) :
    Matrix σ A (WittSubspaceNs46 p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def wittSubspaceDef_758 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def coeffDef_52 (s : WittSubspaceNs46 p) : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p) := (s.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p)

variable {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

structure MatrixSumZmodStruct8 (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a, MatrixLinearNs1134 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → towerBound → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittSubspaceNs46 p)) a, MatrixLinearNs1134 (fun ω α => Z α ω) →
    MatrixLinearNs1134 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → WittSubspaceNs46 p)) a
  zmod_eq_lem_226 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a
    (g : SchemesCurvesNs400), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => convex_measure_eq_lem_1760 g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a b,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
    (t : ℝ≥0) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a b, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) (i : τ ↪ σ) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → PolynomialRingsNs74 (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a
    (u : σ → WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  wittSubspaceDef_454 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a (α γ : σ) (i : ℕ) (χ : WittSubspaceNs46 p), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittSubspaceNs46 p) ^ i * χ) • w γ)) a = ξ Z w a

def IsMatrixZmodExistsPred6 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (L : ∀ i, Matrix (τ i) σ (WittSubspaceNs46 p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ i, IsFrame (L i)) →
    ∃ E : σ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (hΨ : ConvexMeasureNs826.ConvexMeasureNs748 Ψ),
        (∀ y, MatrixLinearNs1650.artin_galois_eq_lem_1890 hΦ (MatrixLinearNs1650.artin_galois_eq_lem_1890 hΨ y) = y) ∧
        ∀ i, MatrixLinearExpansionNs (MatrixLinearNs1650.artin_galois_eq_lem_1890 hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

end ArtinDedekindLSeries.WittSubspaceNs408
