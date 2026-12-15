import Proofs.AbelianHeights.BrodyMatrixLinear1496
import Proofs.MatrixLinear.BrodyMatrixLinearEq
import Proofs.ComplexAnalytic.Log2CompactEventuallyPred2

noncomputable section

open MeasureTheory Metric Set Filter Topology MvPolynomial

namespace Arithmetic2.Brody
open Hyperbolic Hyperbolic.Log2 V.EffectiveForm

def IsDerivExpLePred : Prop := ∀ (N n : ℕ) (C : Log2.MatrixLinearClassesNs N n) (φ : Space2 N → ℝ) (x : Space2 N) (D : ℝ)
  (g : Space2 N ≃ₗ[ℂ] Space2 N) (c : Fin n → Space2 C.R), C.IsMatrixLinearMemPred60 0 φ → x ∈ C.tot_deg_ne_zero_lem_2 → C.toPair.CoreArithmeticNs166 0 x →
  (∀ X, C.toPair.IsDisc X → X 0 = x → matrixNormDef (g x) (g (deriv X 0)) ≤ D) → C.LinearRecurrenceNs4 x c →
    matrixMatrixDef_4 (Fin.cons (g x) fun j => g (schemes_curves_prop_lem_8 C.field x (c j)) : Fin (n + 1) → Space2 N) ≤
      matrixNormSumDef (g x) ^ (n + 1) * Real.exp (D + C.logDef_16 0 φ x c)

def IsMatrixDetDerivEqZeroPred : Prop := ∀ (N n : ℕ) (C : Log2.MatrixLinearClassesNs N n) (φ : Space2 N → ℝ) (x : Space2 N) (L : ℝ)
  (P : Space2 N →L[ℂ] Space2 n) (c : Fin n → Space2 C.R), C.IsMatrixLinearMemPred60 0 φ → x ∈ C.tot_deg_ne_zero_lem_2 → C.toPair.CoreArithmeticNs166 0 x →
  0 < L → P x = 0 → (∀ X, C.toPair.IsDisc X → X 0 = x → matrixNormSumDef (P (deriv X 0)) ≤ L) → C.LinearRecurrenceNs4 x c →
    ‖(Matrix.of fun j => P (schemes_curves_prop_lem_8 C.field x (c j))).det‖ ^ 2 ≤ 3 * L ^ n * Real.exp (C.logDef_16 0 φ x c)

def IsAnalyticDerivLogEventuallyPred : Prop := ∀ (N n : ℕ) (C : Log2.MatrixLinearClassesNs N n) (U : Set (Space2 n)) (χ : Space2 n → Space2 N)
  (c : Space2 n → Fin n → Space2 C.R) (g : Space2 n → ℂ) (w : Space2 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.IsFrame (χ t) (derivDef_128 χ t) ∧ C.LinearRecurrenceNs4 (χ t) (c t) ∧
    (∀ j, schemes_curves_prop_lem_8 C.field (χ t) (c t j) = fderiv ℂ χ t (convexMeasureDef_898 j)) ∧ g t ≠ 0 ∧
    w t = C.logDef_16 0 (C.IsAbsExistsPred38 0) (χ t) (c t) - (1 + 0) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.IsMatrixLinearMemPred60 0 φ → -D ≤ φ (χ s)) →
  ∀ t ∈ U, IsMatrixLinearEqPred1816 (Real.exp (C.logDef_16 0 (C.IsAbsExistsPred38 0) (χ t) (c t))) w t

def IsDerivEqZeroPred {N n : ℕ} (C : Pair N n) (η : Space2 N → Space2 n) (L : ℝ) (x : Space2 N) : Prop := AnalyticAt ℂ η x ∧
  fderiv ℂ η x x = 0 ∧ ∀ X, C.IsDisc X → X 0 = x → matrixNormSumDef (fderiv ℂ η x (deriv X 0)) ≤ L

def IsMvpolyPolyLogEventuallyPred : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : CombinatoricsGraphNs30 n) (u : Log2.ComplexAnalyticNs16 C Z),
  0 < n → (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∃ D, ∀ᶠ x in 𝓝 (Z.artin_galois_eq_lem_56 u.num 1 p), C.IsDerivLePred x D) →
  (∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, eval p.1 h ≠ 0 → C.CoreArithmeticNs166 0 (Z.artin_galois_eq_lem_56 u.num 1 p)) →
  ∃ (w : Space2 n × ℂ → ℝ) (A : ℝ), Z.IsMatrixLinearEqPred802 w ∧ (∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + 1 * Real.log (1 + matrixNormSumDef p.1) -
      ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p))) ∧
    ∀ (η : Space2 (M + 1) → Space2 n) (L : ℝ) U t, 0 < L → Z.IsDiffOnDiffMemPred U t →
      (∀ ξ ∈ U, IsDerivEqZeroPred C η L (Z.artin_galois_eq_lem_56 u.num 1 (ξ, t ξ))) → ∀ ξ ∈ U,
        IsMatrixLinearEqPred1816 ((3 * L ^ n)⁻¹ * matrixDetDerivDef_2 (fun ζ => η (Z.artin_galois_eq_lem_56 u.num 1 (ζ, t ζ))) ξ) (fun ζ => w (ζ, t ζ)) ξ

def IsMvpolyPolyInjExistsPred2 : Prop := ∀ (N n M e : ℕ) (C : Pair N n) (S : Set (Space2 (M + 1)))
  (a₀ : Fin (M + 1) → MvPolynomial (Fin N) ℂ) (T : Fin n → Fin (M + 1)) (c R : ℝ), 0 ∉ S →
  (∀ y ∈ S, ∀ a : ℂ, a ≠ 0 → a • y ∈ S) → ArtinGaloisNs60 S c → (∀ i, (a₀ i).IsHomogeneous e) → Function.Injective T →
  (∀ y ∈ C.tot_deg_ne_zero_lem_2, ∃ a : Fin (M + 1) → MvPolynomial (Fin N) ℂ, (fun i => eval y (a i)) ∈ S ∧
    ∀ z ∈ C.matrix_linear_nonempty_lem_12, ∀ i j, eval z (a i * a₀ j) = eval z (a j * a₀ i)) →
  ∀ x ∈ C.tot_deg_ne_zero_lem_2, eval x (a₀ 0) ≠ 0 → matrixNormSumDef (fun i => eval x (a₀ i) / eval x (a₀ 0)) ≤ R →
    IsDerivEqZeroPred C (fun y j => eval y (a₀ (T j)) / eval y (a₀ 0)) (c * R ^ 2) x

def ArtinGaloisDefsNs : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (u : ι → K), IsTranscendenceBasis k τ → ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧
    ∀ η : Space2 n, aeval η f ≠ 0 → ∃ z : ι → ℂ, ∀ H : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim τ u) H = 0 → aeval (Sum.elim η z) H = 0

def IsMvpolyPolyNormExistsPred4 (G : ℕ → ℕ) : Prop := ∀ (g n N : ℕ) (H : Fin N → MvPolynomial (Option (Fin n)) ℤ), n + N ≤ g →
  (∀ b, H b ≠ 0 ∧ Bounded2 g (H b)) → ∃ h_eq_hyp_66 : Space2 n, ∀ η ∈ ball h_eq_hyp_66 (G g : ℝ)⁻¹, ∀ b (x : ℂ),
    aeval (fun o : Option (Fin n) => o.elim x η) (H b) = 0 → ‖x‖ ≤ G g

def IsPolynomialRingsEqPred770 : Prop := IsMatrixExistsPred148 → CoreArithmeticStruct482 → IsMvpolyPolyCompactIffPred → IsSumIffPred8 → Log2.IsContMatrixAbsExistsPred2 → Log2.IsMatrixLinearLePred108 → IsDerivExpLePred
def IsPolynomialRingsEqPred180 : Prop := CoreArithmeticStruct482 → IsMvpolyPolyCompactIffPred → IsSumIffPred8 → IsDerivExpLePred → IsMatrixDetDerivEqZeroPred
def IsPolynomialRingsEqPred1664 : Prop := IsMatrixExistsPred148 → CoreArithmeticStruct482 → IsMvpolyPolyCompactIffPred → CoreArithmeticNs144 → Log2.IsContMatrixAbsExistsPred2 → Log2.IsCompactEventuallyPred2 → Log2.IsComplexAnalyticEventuallyPred →
  IsAnalyticDerivLogEventuallyPred
def IsPolynomialRingsEqPred980 : Prop := ConvexMeasureNs814 → CoreArithmeticStruct482 → IsConvexMeasureLePred142 → IsSumIffPred8 → Log2.ArtinGaloisNs2006 → Log2.IsCompactEventuallyPred2 →
  Log2.IsMatrixLinearLePred108 → Log2.IsAnalyticLogNormEventuallyPred → IsMatrixDetDerivEqZeroPred → IsAnalyticDerivLogEventuallyPred → IsMvpolyPolyLogEventuallyPred
def IsPolynomialRingsEqPred1296 : Prop := CoreArithmeticStruct482 → IsMvpolyPolyInjExistsPred2
def IsPolynomialRingsEqPred1682 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyNormExistsPred4 G'

end Arithmetic2.Brody
