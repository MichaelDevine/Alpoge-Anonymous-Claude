import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsPolynomialRingsExistsPred302 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ absDef_314 g, (∀ (γ : IsMultiplicativeSpectrumPoint g) x, complexAnalyticDef (arithmeticAction γ.1 τ) (complexAnalyticDef_30 ℝ γ *ᵥ x) = complexAnalyticDef τ x) ∧
  (∀ B, 1 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ absDef_314 g,
    (∀ (B μ : ℝ) (A : AbelianHeightsNs14 g ℝ), 0 ≤ μ → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 B (artinGaloisDef_132 τ') → (∀ x, complexAnalyticDef τ' (A *ᵥ x) ≤ μ ^ 2 * complexAnalyticDef τ x) →
      AbelianHeightsNs314 (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : IsMultiplicativeSpectrumPoint g, Eqv κ (arithmeticAction γ.1 τ) (arithmeticAction γ.1 τ')) ∧
      (∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (κ * B) (artinGaloisDef_132 τ')) ∧
      ∀ (B : ℝ) (γ : IsMultiplicativeSpectrumPoint g), τ' = arithmeticAction γ.1 τ → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → AbelianHeightsNs314 (C * B * κ) γ.1 ∧ AbelianHeightsNs314 (C * B * κ) (γ⁻¹).1
def IsMvpolyPolyExistsPred212 : Prop := ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → PolynomialRingsNs10 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := convex_measure_eq_lem_4730 r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ MatrixLinearNs4, eval (convex_measure_eq_lem_4730 r y u) (mvpolyPolyMvpolyDef_446 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → ConvexMeasureNs2124 (mvpolyPolyMvpolyDef_446 h) b o') ∧ eval o D ≠ 0 ∧ (polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o).Finite ∧
    (polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o).Nonempty ∧ ((polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o).ncard : ℝ) ≤ X ∧ IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 (mvpolyPolyMvpolyDef_446 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → IsExpAbsExistsPred (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def IsMvpolyPolyExistsPred284 : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 (g + g) (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + g)))
  (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g), 2 ≤ X → PolynomialRingsNs10 X h → MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsComplexAnalyticMemPred16 S → IsConnected S →
  WittSubspaceNs122 S Γ ρ → (∀ γ ∈ Γ, TensorLiouvilleNs68 4 γ.1 1) → IsCardExistsPred20 X S Γ → IsMvpolyPolyExpExistsPred16 c₀ X S →
  ∃ r y n β convex_measure_exists_lem_240 T A a τ₀, MvpolyPolyStruct194 (mvpolyPolyMvpolyDef_446 h) S Γ ρ X r y n β convex_measure_exists_lem_240 T ∧ ArtinGaloisNs636 c₀ ρ (complexAnalyticDef_130 S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : IsMultiplicativeSpectrumPoint g, AbelianHeightsNs314 (Real.exp (X ^ c)) (artinGaloisDef_132 (arithmeticAction α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (arithmeticAction (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end MatrixLinearNs2372.ComplexAnalyticNs108
