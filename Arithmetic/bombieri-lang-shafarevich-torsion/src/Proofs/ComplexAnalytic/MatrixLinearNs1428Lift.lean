import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
    (β : ℂ → WittSubspaceNs134 G d e) : Prop where
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ β MatrixLinearNs4
  mem : ∀ u ∈ MatrixLinearNs4, β u ∈ S
  core_arithmetic_prop_of_prime_lem_8 : ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def IsAbsExistsPred294 (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def AbelianHeightsNs380 (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def IsMvpolyPolyAnalyticExistsPred6 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f MatrixLinearNs4 →
    (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → TensorLiouvilleUltraNs G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ ∀ u ∈ MatrixLinearNs4, (f u, β u) ∈ S) ∧
      ∀ u ∈ MatrixLinearNs4, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = IsAbsEqPred26 γ (β u)
def IsComplexAnalyticEqPred12 : Prop := IsComplexAnalyticEqPred162 → IsMvpolyPolyAnalyticExistsPred2 → IsMvpolyPolyAnalyticExistsPred6
def IsMvpolyPolyEventuallyPred14 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → ∀ φ : WittSubspaceNs134 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, IsAbsEqPred26 γ p.2) = φ p) →
    (∀ (β : ℂ → WittSubspaceNs134 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ derivDef_38 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → IsAbsExistsPred294 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def IsComplexAnalyticEqPred68 : Prop := MatrixZmodStruct → CardZmodStruct → CoreArithmeticNs234 → IsMvpolyPolyAnalyticExistsPred6 → IsMvpolyPolyEventuallyPred14
def MvpolyPolyAnalyticStruct4 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a MatrixLinearNs4 → (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → AbelianHeightsNs380 fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def IsComplexAnalyticEqPred90 : Prop := MvpolyPolyAbsStruct10 → MvpolyPolyAnalyticStruct4
def IsMvpolyPolyMemPred2 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)), AnalyticMvpolyPolyStruct h S Γ → ∀ F : WittSubspaceNs134 G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, IsAbsEqPred26 γ p.2) = F p) → (∀ β, Lift h S β → AbelianHeightsNs380 fun u => F (β u)) →
    ComplexAnalyticNs22 S Prod.fst F
def IsComplexAnalyticEqPred228 : Prop := IsComplexAnalyticEqPred162 → MvpolyPolyAbsStruct10 → IsMvpolyPolyAnalyticExistsPred6 → MvpolyPolyAnalyticStruct4 → IsMvpolyPolyMemPred2
def IsDiffOnDiffAbsExistsPred2 : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k MatrixLinearNs4 → (∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, |(k u).im| ≤ C * (1 + u.im)) →
  IsAbsExistsPred294 fun u => |(k u).re|
def IsComplexAnalyticEqPred64 : Prop := IsDiffOnDiffNormLePred8 → IsDiffOnDiffAbsExistsPred2
def IsAnalyticNormAbsExistsPred2 : Prop := ∀ (g : ℕ) (β : ℂ → complexAnalyticDef_90 g), AnalyticOnNhd ℂ β MatrixLinearNs4 → Set.MapsTo β MatrixLinearNs4 (ArtinGaloisNs2080 g) →
  ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, (∀ p, ‖β u p‖ ≤ C * ackermannBound u) ∧ ∀ i j, |IsAbsExistsPred380 (β u) i j| ≤ C * ackermannBound u
def IsComplexAnalyticEqPred300 : Prop := ConvexMeasureNs1344 → CoreArithmeticNs820 → CoreArithmeticNs2978 → IsDiffOnDiffNormLePred8 → IsAnalyticNormAbsExistsPred2
def PolynomialRingsNs1400 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), IsAnalyticMatrixMatrixEqPred ℝ H {u0} → IsAnalyticMatrixMatrixEqPred ℝ K {u0} → IsAnalyticMatrixMatrixEqPred ℝ y {u0} → IsAnalyticMatrixMatrixEqPred ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, convexMeasureDef_96 ℝ H u w = H u * convexMeasureDef_96 ℝ K u (I * w) ∧
      H u * convexMeasureDef_96 ℝ y u w = convexMeasureDef_96 ℝ q u (I * w)) →
    0 ≤ derivDef_38 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (derivDef_38 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → convexMeasureDef_96 ℝ y u0 1 = 0)
def IsComplexAnalyticEqPred198 : Prop := PolynomialRingsNs994 → PolynomialRingsNs1400

end OptimalSubvarieties.MatrixLinearNs1428
