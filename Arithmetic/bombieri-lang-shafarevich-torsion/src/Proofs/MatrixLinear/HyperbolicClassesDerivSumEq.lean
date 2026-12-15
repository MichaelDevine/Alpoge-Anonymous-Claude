import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

variable {N n : ℕ}

def deriv_sum_eq_lem_42 (G : MvPolynomial (Fin N) ℂ) (y : Space2 N) : Space2 N := fun i => MvPolynomial.eval y (MvPolynomial.pderiv i G)

structure Cone (N n : ℕ) where
  count : ℕ
  val_fld_3402 : ℕ
  eqn : Fin count → MvPolynomial (Fin N) ℂ
  dim : n + 1 + val_fld_3402 = N
  homogeneous : ∀ j, ∃ e, (eqn j).IsHomogeneous e
  smooth : ∀ y : Space2 N, y ≠ 0 → (∀ j, MvPolynomial.eval y (eqn j) = 0) → ∃ μ : Fin val_fld_3402 → Fin count,
    LinearIndependent ℂ (fun a => deriv_sum_eq_lem_42 (eqn (μ a)) y) ∧ ∃ h, MvPolynomial.eval y h ≠ 0 ∧
      ∀ j, h * eqn j ∈ Ideal.span (Set.range fun a => eqn (μ a))

def matrixMatrixDef_4 {k : ℕ} (B : Fin k → Space2 N) : ℝ := (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det.re

def matrixNormDef (y V : Space2 N) : ℝ := (matrixNormSumDef y * matrixNormSumDef V - ‖star y ⬝ᵥ V‖ ^ 2) / matrixNormSumDef y ^ 2

def convexMeasureDef_116 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (V : Space2 k) : ℝ := (star V ⬝ᵥ H.mulVec V).re

def IsMatrixLinearNeZeroPred2 (φ : Space2 N → ℝ) : Prop := ContDiffOn ℝ ∞ φ {0}ᶜ ∧ ∀ (c : ℂ) y, c ≠ 0 → φ (c • y) = φ y

def derivIntegralDef (X : ℂ → Space2 N) : ℝ := ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)

def logDef_16 (δ : ℝ) (φ : Space2 N → ℝ) (y : Space2 N) (B : Fin (n + 1) → Space2 N) : ℝ :=
  (1 + δ) * Real.log (matrixMatrixDef_4 B) - (n + 1 - δ) * Real.log (matrixNormSumDef y) + φ y

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def ConvexMeasureAlgebraNs (f : ℂ → E) : Prop := ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
  IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1)

def IsAnalyticDerivNormLePred (T : ℝ) (f : ℂ → E) : Prop := AnalyticOnNhd ℂ f (closedBall 0 1) ∧
  (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ T) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ T

end Classes

namespace Cone
variable (C : Cone N n)

def matrix_linear_nonempty_lem_12 : Set (Space2 N) := {y | y ≠ 0 ∧ ∀ j, MvPolynomial.eval y (C.eqn j) = 0}

def ConvexMeasureConeNs6 (y V : Space2 N) : Prop := ∀ j, deriv_sum_eq_lem_42 (C.eqn j) y ⬝ᵥ V = 0

def IsFrame (y : Space2 N) (B : Fin (n + 1) → Space2 N) : Prop :=
  y ∈ C.matrix_linear_nonempty_lem_12 ∧ (∀ a, C.ConvexMeasureConeNs6 y (B a)) ∧ LinearIndependent ℂ B

def ArtinGaloisNs1820 (K : Space2 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.matrix_linear_nonempty_lem_12 ∧
  (∀ y ∈ C.matrix_linear_nonempty_lem_12, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ c : ℂ, c ≠ 0 → K y = (‖c‖ ^ 2 : ℝ) • K (c • y)) ∧
  ∀ (X : ℂ → Space2 N) (B : ℂ → Fin (n + 1) → Space2 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.IsFrame (X t) (B t)) →
      derivDef_60 (fun t => Real.log (matrixMatrixDef_4 (B t))) z 1 = convexMeasureDef_116 (Matrix.of (K (X z))) (deriv X z)

def IsDisc (X : ℂ → Space2 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12

def IsDerivLePred (x : Space2 N) (D : ℝ) : Prop := ∀ X, C.IsDisc X → X 0 = x → matrixNormDef x (deriv X 0) ≤ D

def CoreArithmeticNs166 (δ : ℝ) (x : Space2 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → Space2 N) (B : ℂ → Fin (n + 1) → Space2 N),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ B (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (B z)) →
    logDef_16 δ 0 x (B 0) - A ≤ Real.circleAverage (fun z => logDef_16 δ 0 (X z) (B z)) 0 1

def AbelianHeightsConstantsNs (X : ℂ → Space2 N) (B : ℂ → Fin n → Space2 N) (L : ℂ → Fin (n + 1) → Space2 N) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (Fin.cons (X z) (B z)) ∧
    ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space2 N) b = if a = b then 1 else 0

def IsMatrixLinearEqPred736 (T : ℝ) (X : ℂ → Space2 N) (B : ℂ → Fin n → Space2 N) (L : ℂ → Fin (n + 1) → Space2 N) : Prop :=
  C.AbelianHeightsConstantsNs X B L ∧ IsAnalyticDerivNormLePred T X ∧ IsAnalyticDerivNormLePred T B ∧ IsAnalyticDerivNormLePred T L

def ComplexAnalyticStruct8 (ρ T : ℝ) (X V : ℂ → Space2 N) (Y : ℂ → ℂ → Space2 N) : Prop :=
  (∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ∈ C.matrix_linear_nonempty_lem_12) ∧
  ∃ (W : ℂ → Space2 N) (R : ℂ → ℂ → Space2 N), IsAnalyticDerivNormLePred T W ∧ ∀ t ∈ ball (0 : ℂ) ρ, IsAnalyticDerivNormLePred T (R t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Y t z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z) ∧
      Y t 0 = X 0 ∧ deriv (Y t) 0 = deriv X 0 + t • deriv V 0

end Cone

structure MatrixLinearClassesNs (N n : ℕ) extends Cone N n where
  matrix_linear_dvd_of_ideal_prime_lem : Space2 N → Fin N → Fin N → ℂ
  artin_galois_prop_lem_800 : toCone.ArtinGaloisNs1820 matrix_linear_dvd_of_ideal_prime_lem

namespace MatrixLinearClassesNs
variable (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ)

def sum_eq_lem_32 (y V : Space2 N) : ℝ :=
  (1 + δ) * convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V - (n + 1 - δ) * matrixNormDef y V + derivDef_60 φ y V

def IsExpSumExistsPred (y : Space2 N) : Prop := ∃ V : Fin n → Space2 N, C.IsFrame y (Fin.cons y V) ∧
  ∑ j, C.sum_eq_lem_32 δ φ y (V j) < n ∧ Real.exp (-φ y) * matrixNormSumDef y ^ (n + 1) < matrixMatrixDef_4 (Fin.cons y V : Fin (n + 1) → Space2 N)

def IsMatrixLinearMemPred60 : Prop := IsMatrixLinearNeZeroPred2 φ ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, C.IsExpSumExistsPred δ φ y

def IsAbsExistsPred38 (y : Space2 N) : ℝ := sInf {a | ∃ ψ, C.IsMatrixLinearMemPred60 δ ψ ∧ ψ y = a}

def derivLogNormDef (X : ℂ → Space2 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.sum_eq_lem_32 δ φ (X z) (deriv X z)

def wittSubspaceDef_534 (ε : ℝ) (X : ℂ → Space2 N) : ℝ := matrixNormDef (X 0) (deriv X 0) - C.derivLogNormDef δ φ X - ε * derivIntegralDef X

def MatrixLinearNs106 (x : Space2 N) (X : ℂ → Space2 N) : Prop := C.IsDisc X ∧ (∃ c : ℂ, X 0 = c • x) ∧
  IntegrableOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (ball 0 1)

def IsMvpolyPolyLePred (ε : ℝ) (x : Space2 N) (X : ℂ → Space2 N) : Prop :=
  C.MatrixLinearNs106 x X ∧ ∀ Y, C.MatrixLinearNs106 x Y → C.wittSubspaceDef_534 δ φ ε Y ≤ C.wittSubspaceDef_534 δ φ ε X

def IsMvpolyPolyPropPred76 {R : ℕ} (e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, matrixNormSumDef y = 1 →
    (∀ i, C.ConvexMeasureConeNs6 y fun l => MvPolynomial.eval y (σ i l)) ∧
    (∀ V, C.ConvexMeasureConeNs6 y V → V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
    (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).PosDef ∧
    ∀ b : Fin n → Space2 N, C.IsFrame y (Fin.cons y b) →
      (∀ ξ : Space2 N, ξ ⬝ᵥ y = 0 → matrixNormSumDef (fun j => ξ ⬝ᵥ b j) =
        convexMeasureDef_116 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j))
          fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) →
      ∑ j, C.sum_eq_lem_32 δ φ y (b j) ≤ n ∧ Real.exp (-φ y) ≤ matrixMatrixDef_4 (Fin.cons y b : Fin (n + 1) → Space2 N)

end MatrixLinearClassesNs

end Arithmetic2.Hyperbolic
