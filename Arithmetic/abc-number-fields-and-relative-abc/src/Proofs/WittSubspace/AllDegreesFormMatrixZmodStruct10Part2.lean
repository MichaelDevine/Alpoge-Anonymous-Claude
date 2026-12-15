import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart2
import Proofs.WittSubspace.MatrixLinearNs1650ZmodZmod172
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 CoreArithmeticNs168 MatrixLinearExpansionNs convexMeasureDef_274)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def MatrixZmodStruct10 (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → towerBound → ZMod (p ^ n)) → Matrix σ A (WittSubspaceNs46 p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def IsFrame {A σ : Type} (w : Matrix σ A (WittSubspaceNs46 p)) : Prop :=
  LinearIndependent (MatrixLinearNs370.AlgClosureLoc6 p) fun α l => (w α l).coeff 0

def matrixMatrixDef_234 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittSubspaceNs46 p)
    (w : Matrix σ A (WittSubspaceNs46 p)) :
    Matrix σ A (WittSubspaceNs46 p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def wittSubspaceDef_758 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def coeffDef_52 (s : WittSubspaceNs46 p) : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p) := (s.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p)

variable {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

structure MatrixSumZmodStruct8 (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) a,
      MatrixLinearNs1134 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → towerBound → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittSubspaceNs46 p)) a,
        MatrixLinearNs1134 (fun ω α => Z α ω) →
    MatrixLinearNs1134 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittSubspaceNs46 p)) a
  zmod_eq_lem_226 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a
    (g : SchemesCurvesNs400), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => convex_measure_eq_lem_1760 g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a b,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p))
    (t : ℝ≥0) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a b, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) (i : τ ↪ σ) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a,
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → PolynomialRingsNs74 (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a
    (u : σ → WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  wittSubspaceDef_454 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) a (α γ : σ) (i : ℕ) (χ : WittSubspaceNs46 p), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) →
        IsFrame w →
    (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (m + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittSubspaceNs46 p) ^ i * χ) • w γ)) a = ξ Z w a

def MatrixSumZmodStruct2 (ξ : MatrixZmodStruct10 W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) a,
    MatrixLinearNs1134 (fun ω α => Z α ω) → MatrixLinearNs1134 (fun ω α => Z' α ω) → IsFrame w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(MatrixLinearNs370.H fun ω => Z α ω - Z' α ω)

def IsMatrixInjZmodEqPred (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, IsConvexMeasureLePred8 (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittSubspaceNs46 p))) →
    ∑ v, norm_integral_eq_of_measurable_lem (ξ Z w a) * (norm_integral_eq_of_measurable_lem (ξ Z w a) - dist (u v) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a)) -
        ∑ β, (mass_2 n κ (fun j => a (top β, j)) - mass_2 n κ fun j => a (bot β, j)) ≤
      tensorLiouvilleDef_126 (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s)) (ξ Z (matrixMatrixDef_234 top bot s w) a)

def MatrixInjZmodStruct (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix Bool A (WittSubspaceNs46 p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) →
        IsFrame w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : WittSubspaceNs46 p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p))
        (fun v => c v • ξ Z (matrixMatrixDef_234 (fun _ : Unit => false) (fun _ => true) (N v : WittSubspaceNs46 p) w)
            (wittSubspaceDef_758 j))
        (coeffDef_52 s))
      ((∑ v, c v) • ξ Z (matrixMatrixDef_234 (fun _ : Unit => false) (fun _ => true) s w) (wittSubspaceDef_758 j)) ≤
          √(2 * κ)

def IsMatrixZmodExistsPred6 (ξ : MatrixZmodStruct10 W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (L : ∀ i, Matrix (τ i) σ (WittSubspaceNs46 p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ i, IsFrame (L i)) →
    ∃ E : σ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (hΨ : ConvexMeasureNs826.ConvexMeasureNs748 Ψ),
        (∀ y, MatrixLinearNs1650.artin_galois_eq_lem_1890 hΦ (MatrixLinearNs1650.artin_galois_eq_lem_1890 hΨ y) = y) ∧
        ∀ i, MatrixLinearExpansionNs (MatrixLinearNs1650.artin_galois_eq_lem_1890 hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def matrixDef_474 {σ : Type} [DecidableEq σ] (β : σ) (z : WittSubspaceNs46 p) : Matrix Unit (σ × Bool) (WittSubspaceNs46 p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def WittZmodStruct (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → towerBound → ZMod (p ^ n)),
    MatrixLinearNs1134 (fun ω α => E α ω) → ∃ b : CoreArithmeticNs168 ζ κ j E, ∀ β (z : WittSubspaceNs46 p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : WittSubspaceNs46 p,
      (WittVector.frobenius)^[D + j β] x = z →
        MatrixLinearExpansionNs (convexMeasureDef_274 (MatrixLinearNs1650.coeffZmodWittDef (n := j β + 1) (fun y => ((b.X β).CombinatoricsGraphNs350 y).map (b.matrixLinearDef_900 β)) D x) •
            (((b.X β).CombinatoricsGraphNs350 0).map (b.matrixLinearDef_900 β)).up)
          (ξ E (matrixDef_474 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure WittSubspaceNs702 (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : MatrixLinearNs1650.PolynomialRingsNs34 ζ κ
  IsAbsExistsPred204 : MatrixSumZmodStruct8 ζ ξ κ
  mod : MatrixSumZmodStruct2 ξ l
  polynomial_rings_mem_of_has_deriv_deriv_lem : IsMatrixInjZmodEqPred ξ κ
  fibre : MatrixInjZmodStruct ξ κ
  transport : IsMatrixZmodExistsPred6 ξ
  action : WittZmodStruct ζ ξ κ

def IsZmodExistsPred12 {η : ℝ} {Λ : Finset ℝ} (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, MatrixLinearNs370.coreArithmeticDef_804 η l ⊆ MatrixLinearNs1650.matrix_linear_eq_lem_80 p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ lam) →
    ∃ (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n), ZmodZmodStruct ζ (MatrixLinearNs1650.sumDef_208 η Λ) (MatrixLinearNs1650.primeSumDef η Λ) lam ∧
      WittSubspaceNs702 ζ ξ (MatrixLinearNs1650.sumDef_208 η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        MatrixLinearNs1134 (fun ω α => E α ω) →
        dist (ζ E a) (absDef_114 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * MatrixLinearNs370.absDef_16 η))

end Arithmetic2.AllDegreesForm
