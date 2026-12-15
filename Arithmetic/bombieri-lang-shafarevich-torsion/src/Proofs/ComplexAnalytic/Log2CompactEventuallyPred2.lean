import Proofs.MatrixLinear.Log2SchemesCurves8

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

def IsCompactEventuallyPred2 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.IsMatrixLinearMemPred60 δ fun _ => c) ∧
  (∀ φ, C.IsMatrixLinearMemPred60 δ φ → ∀ᶠ δ' in 𝓝 δ, C.IsMatrixLinearMemPred60 δ' φ) ∧
  (∀ φ, IsMatrixLinearNeZeroPred2 φ → ∀ y ∈ C.matrix_linear_nonempty_lem_12, (∀ c : ℂ, c ≠ 0 → C.IsExpSumExistsPred δ φ y → C.IsExpSumExistsPred δ φ (c • y)) ∧
    (y ∉ C.tot_deg_ne_zero_lem_2 → C.IsExpSumExistsPred δ φ y) ∧ ∀ V, C.ConvexMeasureConeNs6 y V → C.sum_eq_lem_32 δ φ y V < 0 → C.IsExpSumExistsPred δ φ y) ∧
  ∀ φ, IsMatrixLinearNeZeroPred2 φ → ∀ S ⊆ C.matrix_linear_nonempty_lem_12, IsCompact S → (∀ y ∈ S, C.IsExpSumExistsPred δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_linear_nonempty_lem_12 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.ConvexMeasureConeNs6 y V → derivDef_60 ψ y V ≤ derivDef_60 φ y V + η * matrixNormDef y V) → C.IsExpSumExistsPred δ ψ y

def IsComplexAnalyticExistsPred10 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ ψ : Space2 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.IsMatrixLinearMemPred60 δ φ → IsMatrixLinearNeZeroPred2 ψ → (∀ y ∈ C.matrix_linear_nonempty_lem_12, ψ y ≤ φ y + η → C.IsExpSumExistsPred δ ψ y) →
    ∃ χ, C.IsMatrixLinearMemPred60 δ χ ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def IsComplexAnalyticEventuallyPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (ψ : Space2 N → ℝ) (y : Space2 N), 0 < n →
  IsMatrixLinearNeZeroPred2 ψ → C.IsExpSumExistsPred δ ψ y → (∀ᶠ z in 𝓝[C.matrix_linear_nonempty_lem_12] y, ∀ η > 0, ∃ φ, C.IsMatrixLinearMemPred60 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.IsMatrixLinearMemPred60 δ φ ∧ φ y < ψ y

def IsAnalyticLogNormEventuallyPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (U : Set (Space2 n)) (χ : Space2 n → Space2 N)
  (c : Space2 n → Fin n → Space2 C.R) (g : Space2 n → ℂ) (w : Space2 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.IsFrame (χ t) (derivDef_128 χ t) ∧ C.LinearRecurrenceNs4 (χ t) (c t) ∧
    (∀ j, schemes_curves_prop_lem_8 C.field (χ t) (c t j) = fderiv ℂ χ t (convexMeasureDef_898 j)) ∧ g t ≠ 0 ∧
    w t = C.logDef_16 δ (C.IsAbsExistsPred38 δ) (χ t) (c t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.IsMatrixLinearMemPred60 δ φ → -D ≤ φ (χ s)) →
  ConvexMeasureNs1542 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, IsConvexMeasureMemPred2 (ball t r) c w

def ConvexMeasureNs698 : Prop := ∀ (N n M e e' : ℕ) (C : Pair N n) (S Δ : Set (Space2 M)) (a₀ : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), 0 ∉ S → (∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) →
  IsPolynomialRingsExistsPred476 S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a₀ i).IsHomogeneous e') →
  (∀ y ∈ C.tot_deg_ne_zero_lem_2, ∃ a : Fin M → MvPolynomial (Fin N) ℂ, (fun i => MvPolynomial.eval y (a i)) ∈ S ∧
    ∀ z ∈ C.matrix_linear_nonempty_lem_12, ∀ i j, MvPolynomial.eval z (a i * a₀ j) = MvPolynomial.eval z (a j * a₀ i)) →
  (∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a₀ i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.tot_deg_ne_zero_lem_2, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a₀ i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.IsDerivLePred x D

def derivDef_2 {A : Type} [CommRing A] {r N P : ℕ} (l : Fin N → (Fin r → Fin P) → A) (y : Fin N → A)
    (B : Fin r → Fin P → A) : A := ∑ i, ∑ α, l i α * (y i * mvpolyPolyMvpolyDef B α)

structure ComplexAnalyticNs16 {M n : ℕ} (C : Pair (M + 1) n) (Z : CombinatoricsGraphNs30 n) where
  num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  lift : Fin n → Fin C.R → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin C.P) → ℂ
  num_zero : num 0 = Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ 1)
  basis : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, Z.artin_galois_eq_lem_56 num 1 p ∈ C.tot_deg_ne_zero_lem_2 ∧ C.LinearRecurrenceNs4 (Z.artin_galois_eq_lem_56 num 1 p) fun j => Z.artin_galois_eq_lem_56 (lift j) 1 p
  mvpoly_poly_ideal_eq_zero_lem_10 : ∀ U t, Z.IsDiffOnDiffMemPred U t → ∀ ξ ∈ U, ∀ j, fderiv ℂ (fun ζ => Z.artin_galois_eq_lem_56 num 1 (ζ, t ζ)) ξ (convexMeasureDef_898 j) =
    schemes_curves_prop_lem_8 C.field (Z.artin_galois_eq_lem_56 num 1 (ξ, t ξ)) (Z.artin_galois_eq_lem_56 (lift j) 1 (ξ, t ξ))
  compare : ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ W, W = C.mvpolyPolyCoeffDef (Z.artin_galois_eq_lem_56 num 1 p) (fun j => Z.artin_galois_eq_lem_56 (lift j) 1 p) →
    matrixNormSumDef (Z.artin_galois_eq_lem_56 num 1 p) * matrixMatrixDef_4 W ≤ B * (‖derivDef_2 coeff (Z.artin_galois_eq_lem_56 num 1 p) W‖ ^ 2 * (1 + matrixNormSumDef p.1)) ∧
    ‖derivDef_2 coeff (Z.artin_galois_eq_lem_56 num 1 p) W‖ ^ 2 * (1 + matrixNormSumDef p.1) ≤ B * (matrixNormSumDef (Z.artin_galois_eq_lem_56 num 1 p) * matrixMatrixDef_4 W)

def IsMvpolyPolyNormExistsPred6 : Prop := ∀ (M n e m j : ℕ) (C : Pair (M + 1) n) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.matrix_linear_nonempty_lem_12, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.matrix_linear_nonempty_lem_12, y = y 0 • Z.artin_galois_eq_lem_56 u.num 1 p) →
  (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖MvPolynomial.eval (Z.artin_galois_eq_lem_56 u.num 1 p) A‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
    c * ‖MvPolynomial.eval (Z.artin_galois_eq_lem_56 u.num 1 p) B‖ ^ 2 * (1 + matrixNormSumDef p.1) ^ j) →
  ∀ p ∈ Z.matrix_linear_nonempty_lem_12, MvPolynomial.eval (Z.artin_galois_eq_lem_56 u.num 1 p) (A * B) ≠ 0 → C.CoreArithmeticNs166 δ (Z.artin_galois_eq_lem_56 u.num 1 p)

def IsMvpolyPolyLogEventuallyPred2 : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : CombinatoricsGraphNs30 n) (u : ComplexAnalyticNs16 C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∃ D, ∀ᶠ x in 𝓝 (Z.artin_galois_eq_lem_56 u.num 1 p), C.IsDerivLePred x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, MvPolynomial.eval p.1 h ≠ 0 →
    C.CoreArithmeticNs166 δ' (Z.artin_galois_eq_lem_56 u.num 1 p)) →
  ∃ (w : Space2 n × ℂ → ℝ) (A : ℝ), Z.IsMatrixLinearExistsPred520 w ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + (1 + δ) * Real.log (1 + matrixNormSumDef p.1) -
    ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p))

end Arithmetic2.Hyperbolic.Log2
