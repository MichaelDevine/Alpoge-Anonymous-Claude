import Proofs.MatrixLinear.HyperbolicMvpolyPolyMvpoly
import Proofs.MatrixLinear.HyperbolicAbelianHeights36

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

def IsCompactEventuallyPred2 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.IsMatrixLinearMemPred60 δ fun _ => c) ∧
  (∀ φ, C.IsMatrixLinearMemPred60 δ φ → ∀ᶠ δ' in 𝓝 δ, C.IsMatrixLinearMemPred60 δ' φ) ∧
  (∀ φ, IsMatrixLinearNeZeroPred2 φ → ∀ y ∈ C.matrix_linear_nonempty_lem_12, (∀ c : ℂ, c ≠ 0 → C.IsExpSumExistsPred δ φ y → C.IsExpSumExistsPred δ φ (c • y)) ∧
    ∀ V, C.ConvexMeasureConeNs6 y V → C.sum_eq_lem_32 δ φ y V < 0 → C.IsExpSumExistsPred δ φ y) ∧
  ∀ φ, IsMatrixLinearNeZeroPred2 φ → ∀ S ⊆ C.matrix_linear_nonempty_lem_12, IsCompact S → (∀ y ∈ S, C.IsExpSumExistsPred δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_linear_nonempty_lem_12 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.ConvexMeasureConeNs6 y V → derivDef_60 ψ y V ≤ derivDef_60 φ y V + η * matrixNormDef y V) → C.IsExpSumExistsPred δ ψ y

def IsDerivAbsExistsPred2 : Prop := ∀ (N n : ℕ) (C : Cone N n) (f : Space2 N → ℝ), IsMatrixLinearNeZeroPred2 f → ∀ η > 0,
  ∃ g : Space2 N → ℝ, IsMatrixLinearNeZeroPred2 g ∧ (∀ y, y ≠ 0 → |g y| ≤ η ∧ ∀ V, |derivDef_60 g y V| ≤ η * matrixNormDef y V) ∧
    ∀ y ∈ C.matrix_linear_nonempty_lem_12, f y + g y = 0 → ∃ V, C.ConvexMeasureConeNs6 y V ∧ fderiv ℝ (f + g) y V ≠ 0

def IsComplexAnalyticExistsPred10 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ ψ : Space2 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.IsMatrixLinearMemPred60 δ φ → IsMatrixLinearNeZeroPred2 ψ → (∀ y ∈ C.matrix_linear_nonempty_lem_12, ψ y ≤ φ y + η → C.IsExpSumExistsPred δ ψ y) →
    ∃ χ, C.IsMatrixLinearMemPred60 δ χ ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def IsComplexAnalyticEventuallyPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (ψ : Space2 N → ℝ) (y : Space2 N), 0 < n →
  IsMatrixLinearNeZeroPred2 ψ → C.IsExpSumExistsPred δ ψ y → (∀ᶠ z in 𝓝[C.matrix_linear_nonempty_lem_12] y, ∀ η > 0, ∃ φ, C.IsMatrixLinearMemPred60 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.IsMatrixLinearMemPred60 δ φ ∧ φ y < ψ y

def CoreArithmeticNs144 : Prop := ∀ (N n : ℕ) (χ : Space2 n → Space2 N) (t₀ : Space2 n) (ψ : Space2 n → ℝ), AnalyticAt ℂ χ t₀ →
  LinearIndependent ℂ (derivDef_128 χ t₀) → (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) →
    ∃ φ, IsMatrixLinearNeZeroPred2 φ ∧ ∀ᶠ t in 𝓝 t₀, φ (χ t) = ψ t

def IsAnalyticLogNormEventuallyPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (U : Set (Space2 n)) (χ : Space2 n → Space2 N)
  (g : Space2 n → ℂ) (w : Space2 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ g U →
  (∀ t ∈ U, C.IsFrame (χ t) (derivDef_128 χ t) ∧ g t ≠ 0 ∧
    w t = logDef_16 δ (C.IsAbsExistsPred38 δ) (χ t) (derivDef_128 χ t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.IsMatrixLinearMemPred60 δ φ → -D ≤ φ (χ s)) →
  ConvexMeasureNs1542 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, IsConvexMeasureMemPred2 (ball t r) c w

def NoEntireCurve {N : ℕ} (S : Set (Space2 N)) : Prop := ∀ f : ℂ → Space2 N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

def IsClosedNeZeroPred {N : ℕ} (S : Set (Space2 N)) : Prop :=
  0 ∉ S ∧ IsClosed (insert 0 S) ∧ ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S

def Brody : Prop := ∀ (N : ℕ) (S : Set (Space2 N)), IsClosedNeZeroPred S → NoEntireCurve S → ∃ D, ∀ X : ℂ → Space2 N,
  DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → matrixNormDef (X 0) (deriv X 0) ≤ D

def ConvexMeasureNs698 : Prop := ∀ (N n M e : ℕ) (C : Cone N n) (S : Set (Space2 M)) (a : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), IsClosedNeZeroPred S → NoEntireCurve S → 0 < e →
  (∀ i, (b i).IsHomogeneous e) → (∀ y ∈ C.matrix_linear_nonempty_lem_12, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.matrix_linear_nonempty_lem_12, MvPolynomial.eval y h ≠ 0 → ∃ D, ∀ᶠ x in 𝓝 y, C.IsDerivLePred x D

def derivDef_2 {R : Type} [CommRing R] {k N : ℕ} (l : Fin N → (Fin k → Fin N) → R) (y : Fin N → R)
    (B : Fin k → Fin N → R) : R := ∑ i, ∑ α, l i α * (y i * mvpolyPolyMvpolyDef B α)

structure ComplexAnalyticNs16 {M n : ℕ} (C : Cone (M + 1) n) (Z : CombinatoricsGraphNs30 n) where
  e : ℕ
  num : Fin (n + 1) → Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ
  num_zero : num 0 0 = Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e)
  frame : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, C.IsFrame (Z.artin_galois_eq_lem_56 (num 0) e p) fun a => Z.artin_galois_eq_lem_56 (num a) e p
  mvpoly_poly_ideal_eq_zero_lem_10 : ∀ U t, Z.IsDiffOnDiffMemPred U t → ∀ ξ ∈ U,
    derivDef_128 (fun ζ => Z.artin_galois_eq_lem_56 (num 0) e (ζ, t ζ)) ξ = fun a => Z.artin_galois_eq_lem_56 (num a) e (ξ, t ξ)
  compare : ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
    matrixNormSumDef (Z.artin_galois_eq_lem_56 (num 0) e p) * matrixMatrixDef_4 (fun a => Z.artin_galois_eq_lem_56 (num a) e p) ≤
      B * (‖derivDef_2 coeff (Z.artin_galois_eq_lem_56 (num 0) e p) fun a => Z.artin_galois_eq_lem_56 (num a) e p‖ ^ 2 * (1 + matrixNormSumDef p.1)) ∧
    ‖derivDef_2 coeff (Z.artin_galois_eq_lem_56 (num 0) e p) fun a => Z.artin_galois_eq_lem_56 (num a) e p‖ ^ 2 * (1 + matrixNormSumDef p.1) ≤
      B * (matrixNormSumDef (Z.artin_galois_eq_lem_56 (num 0) e p) * matrixMatrixDef_4 fun a => Z.artin_galois_eq_lem_56 (num a) e p)

def ComplexAnalyticNs16.core_arithmetic_nonempty_lem {M n : ℕ} {C : Cone (M + 1) n} {Z : CombinatoricsGraphNs30 n} (u : ComplexAnalyticNs16 C Z) (p : Space2 n × ℂ) :
    Space2 (M + 1) := Z.artin_galois_eq_lem_56 (u.num 0) u.e p

def IsMvpolyPolyNormExistsPred6 : Prop := ∀ (M n e m j : ℕ) (C : Cone (M + 1) n) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.matrix_linear_nonempty_lem_12, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.matrix_linear_nonempty_lem_12, y = y 0 • u.core_arithmetic_nonempty_lem p) →
  (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖MvPolynomial.eval (u.core_arithmetic_nonempty_lem p) A‖ ^ 2 * matrixNormSumDef (u.core_arithmetic_nonempty_lem p) ^ ((n + 2) * m) ≤
    c * ‖MvPolynomial.eval (u.core_arithmetic_nonempty_lem p) B‖ ^ 2 * (1 + matrixNormSumDef p.1) ^ j) →
  ∀ p ∈ Z.matrix_linear_nonempty_lem_12, MvPolynomial.eval (u.core_arithmetic_nonempty_lem p) (A * B) ≠ 0 → C.CoreArithmeticNs166 δ (u.core_arithmetic_nonempty_lem p)

def IsMvpolyPolyLogEventuallyPred2 : Prop := ∀ (M n : ℕ) (C : Cone (M + 1) n) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∃ D, ∀ᶠ x in 𝓝 (u.core_arithmetic_nonempty_lem p), C.IsDerivLePred x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, MvPolynomial.eval p.1 h ≠ 0 →
    C.CoreArithmeticNs166 δ' (u.core_arithmetic_nonempty_lem p)) →
  ∃ (w : Space2 n × ℂ → ℝ) (A : ℝ), Z.IsMatrixLinearExistsPred520 w ∧
    ∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + (1 + δ) * Real.log (1 + matrixNormSumDef p.1) - (n + 2 : ℕ) * Real.log (matrixNormSumDef (u.core_arithmetic_nonempty_lem p))

end Arithmetic2.Hyperbolic
