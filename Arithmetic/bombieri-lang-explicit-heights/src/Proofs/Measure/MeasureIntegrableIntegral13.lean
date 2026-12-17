import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

variable {N n : ℕ}

def aux_sym_5438 (G : MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) : AuxStruct22 N := fun i => MvPolynomial.eval y (MvPolynomial.pderiv i G)

structure Cone (N n : ℕ) where
  count : ℕ
  fld_1519 : ℕ
  eqn : Fin count → MvPolynomial (Fin N) ℂ
  dim : n + 1 + fld_1519 = N
  homogeneous : ∀ j, ∃ e, (eqn j).IsHomogeneous e
  smooth : ∀ y : AuxStruct22 N, y ≠ 0 → (∀ j, MvPolynomial.eval y (eqn j) = 0) → ∃ μ : Fin fld_1519 → Fin count,
    LinearIndependent ℂ (fun a => aux_sym_5438 (eqn (μ a)) y) ∧ ∃ h, MvPolynomial.eval y h ≠ 0 ∧
      ∀ j, h * eqn j ∈ Ideal.span (Set.range fun a => eqn (μ a))

def aux_decl_156 {k : ℕ} (B : Fin k → AuxStruct22 N) : ℝ := (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det.re

def aux_decl_566 (y V : AuxStruct22 N) : ℝ := (aux_sym_1914 y * aux_sym_1914 V - ‖star y ⬝ᵥ V‖ ^ 2) / aux_sym_1914 y ^ 2

def aux_sym_1413 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (V : AuxStruct22 k) : ℝ := (star V ⬝ᵥ H.mulVec V).re

def auxDef_262 (φ : AuxStruct22 N → ℝ) : Prop := ContDiffOn ℝ ∞ φ {0}ᶜ ∧ ∀ (c : ℂ) y, c ≠ 0 → φ (c • y) = φ y

def aux_sym_1195 (X : ℂ → AuxStruct22 N) : ℝ := ∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)

def aux_sym_1459 (δ : ℝ) (φ : AuxStruct22 N → ℝ) (y : AuxStruct22 N) (B : Fin (n + 1) → AuxStruct22 N) : ℝ :=
  (1 + δ) * Real.log (aux_decl_156 B) - (n + 1 - δ) * Real.log (aux_sym_1914 y) + φ y

section Classes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def AuxNs627 (f : ℂ → E) : Prop := ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
  IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1)

def integralComplexDerivDef_12 (T : ℝ) (f : ℂ → E) : Prop := AnalyticOnNhd ℂ f (closedBall 0 1) ∧
  (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ T) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ T

end Classes

namespace Cone
variable (C : Cone N n)

def aux_sym_8060 : Set (AuxStruct22 N) := {y | y ≠ 0 ∧ ∀ j, MvPolynomial.eval y (C.eqn j) = 0}

def AuxNs410 (y V : AuxStruct22 N) : Prop := ∀ j, aux_sym_5438 (C.eqn j) y ⬝ᵥ V = 0

def AuxNs564 (y : AuxStruct22 N) (B : Fin (n + 1) → AuxStruct22 N) : Prop :=
  y ∈ C.aux_sym_8060 ∧ (∀ a, C.AuxNs410 y (B a)) ∧ LinearIndependent ℂ B

def AuxNs4021 (K : AuxStruct22 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.aux_sym_8060 ∧
  (∀ y ∈ C.aux_sym_8060, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ c : ℂ, c ≠ 0 → K y = (‖c‖ ^ 2 : ℝ) • K (c • y)) ∧
  ∀ (X : ℂ → AuxStruct22 N) (B : ℂ → Fin (n + 1) → AuxStruct22 N) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ B z →
    (∀ᶠ t in 𝓝 z, C.AuxNs564 (X t) (B t)) →
      aux_sym_3547 (fun t => Real.log (aux_decl_156 (B t))) z 1 = aux_sym_1413 (Matrix.of (K (X z))) (deriv X z)

def AuxNs2932 (X : ℂ → AuxStruct22 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.aux_sym_8060

def derivDef (x : AuxStruct22 N) (D : ℝ) : Prop := ∀ X, C.AuxNs2932 X → X 0 = x → aux_decl_566 x (deriv X 0) ≤ D

def AuxNs337 (δ : ℝ) (x : AuxStruct22 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → AuxStruct22 N) (B : ℂ → Fin (n + 1) → AuxStruct22 N),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ B (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (B z)) →
    aux_sym_1459 δ 0 x (B 0) - A ≤ Real.circleAverage (fun z => aux_sym_1459 δ 0 (X z) (B z)) 0 1

def AuxNs5952 (X : ℂ → AuxStruct22 N) (B : ℂ → Fin n → AuxStruct22 N) (L : ℂ → Fin (n + 1) → AuxStruct22 N) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (Fin.cons (X z) (B z)) ∧
    ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → AuxStruct22 N) b = if a = b then 1 else 0

def auxDef_5547 (T : ℝ) (X : ℂ → AuxStruct22 N) (B : ℂ → Fin n → AuxStruct22 N) (L : ℂ → Fin (n + 1) → AuxStruct22 N) : Prop :=
  C.AuxNs5952 X B L ∧ integralComplexDerivDef_12 T X ∧ integralComplexDerivDef_12 T B ∧ integralComplexDerivDef_12 T L

def aux_decl_738 (ρ T : ℝ) (X V : ℂ → AuxStruct22 N) (Y : ℂ → ℂ → AuxStruct22 N) : Prop :=
  (∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ∈ C.aux_sym_8060) ∧
  ∃ (W : ℂ → AuxStruct22 N) (R : ℂ → ℂ → AuxStruct22 N), integralComplexDerivDef_12 T W ∧ ∀ t ∈ ball (0 : ℂ) ρ, integralComplexDerivDef_12 T (R t) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Y t z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z) ∧
      Y t 0 = X 0 ∧ deriv (Y t) 0 = deriv X 0 + t • deriv V 0

end Cone

structure aux_sym_1527 (N n : ℕ) extends Cone N n where
  aux_sym_3533 : AuxStruct22 N → Fin N → Fin N → ℂ
  aux_sym_2840 : toCone.AuxNs4021 aux_sym_3533

namespace aux_sym_1527
variable (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ)

def aux_sym_198 (y V : AuxStruct22 N) : ℝ :=
  (1 + δ) * aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V - (n + 1 - δ) * aux_decl_566 y V + aux_sym_3547 φ y V

def auxDef_2433 (y : AuxStruct22 N) : Prop := ∃ V : Fin n → AuxStruct22 N, C.AuxNs564 y (Fin.cons y V) ∧
  ∑ j, C.aux_sym_198 δ φ y (V j) < n ∧ Real.exp (-φ y) * aux_sym_1914 y ^ (n + 1) < aux_decl_156 (Fin.cons y V : Fin (n + 1) → AuxStruct22 N)

def auxDef_8313 : Prop := auxDef_262 φ ∧ ∀ y ∈ C.aux_sym_8060, C.auxDef_2433 δ φ y

def auxDef_780 (y : AuxStruct22 N) : ℝ := sInf {a | ∃ ψ, C.auxDef_8313 δ ψ ∧ ψ y = a}

def integralComplexDerivDef_2 (X : ℂ → AuxStruct22 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.aux_sym_198 δ φ (X z) (deriv X z)

def aux_sym_5421 (ε : ℝ) (X : ℂ → AuxStruct22 N) : ℝ := aux_decl_566 (X 0) (deriv X 0) - C.integralComplexDerivDef_2 δ φ X - ε * aux_sym_1195 X

def AuxNs331 (x : AuxStruct22 N) (X : ℂ → AuxStruct22 N) : Prop := C.AuxNs2932 X ∧ (∃ c : ℂ, X 0 = c • x) ∧
  IntegrableOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (ball 0 1)

def complexDef_7 (ε : ℝ) (x : AuxStruct22 N) (X : ℂ → AuxStruct22 N) : Prop :=
  C.AuxNs331 x X ∧ ∀ Y, C.AuxNs331 x Y → C.aux_sym_5421 δ φ ε Y ≤ C.aux_sym_5421 δ φ ε X

def mvpolyMatrixComplexDef_14 {R : ℕ} (e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) : Prop :=
  (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.aux_sym_8060, aux_sym_1914 y = 1 →
    (∀ i, C.AuxNs410 y fun l => MvPolynomial.eval y (σ i l)) ∧
    (∀ V, C.AuxNs410 y V → V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l))) ∧
    (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).PosDef ∧
    ∀ b : Fin n → AuxStruct22 N, C.AuxNs564 y (Fin.cons y b) →
      (∀ ξ : AuxStruct22 N, ξ ⬝ᵥ y = 0 → aux_sym_1914 (fun j => ξ ⬝ᵥ b j) =
        aux_sym_1413 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j))
          fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) →
      ∑ j, C.aux_sym_198 δ φ y (b j) ≤ n ∧ Real.exp (-φ y) ≤ aux_decl_156 (Fin.cons y b : Fin (n + 1) → AuxStruct22 N)

end aux_sym_1527

end aux_sym_5167.AuxNs5459
