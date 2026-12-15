import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.ComplexAnalytic.ComplexAnalyticNs108MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsExpNcardExistsPred2 : Prop := ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → ∃ C : ℕ, C ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → IsMvpolyPolyNormEqZeroPred P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ IsConvexMeasureLePred100 P ρ → C * Y ^ 2 ≤ k → CoreArithmeticNs908 (CoreArithmeticNs586 P) k t 0
def IsMvpolyPolyExpExistsPred20 : Prop := ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → ∃ C : ℕ, C ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (b o : d → ℂ) (ρ Y : ℝ), AnalyticMvpolyPolyStruct h S Γ → IsComplexAnalyticMemPred16 S → (polynomial_rings_eq_lem_776 h b o).Finite →
  (polynomial_rings_eq_lem_776 h b o).Nonempty → IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ → 1 ≤ Y → ((polynomial_rings_eq_lem_776 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsCardExistsPred20 Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : MatrixLinearNs2678 g) (k : ℕ), a.IsAnalyticLtPred ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', CoreArithmeticNs908 MatrixLinearNs42 k a a' ∧ a'.β a'.c = complexAnalyticDef_36 γ q.1

end MatrixLinearNs2372.ComplexAnalyticNs108
