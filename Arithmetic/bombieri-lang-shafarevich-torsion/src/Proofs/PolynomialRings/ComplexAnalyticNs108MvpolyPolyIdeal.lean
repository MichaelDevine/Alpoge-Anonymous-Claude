import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ComplexAnalytic.ComplexAnalyticNs108AbelianHeightsNs314
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMvpolyPolyIdealExistsPred54 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (g + g) (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g)))
  (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g), 2 ≤ X → PolynomialRingsNs10 X h → MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsComplexAnalyticMemPred16 S → IsConnected S →
  WittSubspaceNs122 S Γ ρ → (∀ γ ∈ Γ, TensorLiouvilleNs68 4 γ.1 1) → IsCardExistsPred20 X S Γ → IsMvpolyPolyExpExistsPred16 c₀ X S →
  ∃ r y n β convex_measure_exists_lem_240 T, MvpolyPolyStruct194 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X r y n β convex_measure_exists_lem_240 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : PlacedSiteTensor g ℤ) (K : ℕ) (κ : Fin n → IsMultiplicativeSpectrumPoint g),
      IsComplexAnalyticMemPred8 𝔥 (sym (complexAnalyticDef_116 false s.2.1)) → MatrixLinearNs80 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      ConvexMeasurePermNs (sym (complexAnalyticDef_116 false s.2.1)) (X ^ c) ∨ ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ i,
          ((∃ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β i u).1) b ∧ MatrixLinearNs2860 (fun u => complexAnalyticDef_116 true (β i u).1) (complexAnalyticDef_36 (κ i) b)) →
            complexAnalyticDef_116 true s.2.1 ≠ complexAnalyticDef_36 (κ i) (complexAnalyticDef_116 false s.2.1) → ∀ v' : PlacedSiteTensor g ℤ, ArtinGaloisClosureNs K c fun γ : Γ =>
              CoreArithmeticNs1746 l (complexAnalyticDef_70 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * complexAnalyticDef_70 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → ArtinGaloisClosureNs K c fun γ : Γ =>
            CoreArithmeticNs1746 l (complexAnalyticDef_68 ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * complexAnalyticDef_68 ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end MatrixLinearNs2372.ComplexAnalyticNs108
