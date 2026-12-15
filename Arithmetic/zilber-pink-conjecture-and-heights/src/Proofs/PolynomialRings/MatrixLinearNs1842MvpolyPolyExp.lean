import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct
import Proofs.ComplexAnalytic.MatrixLinearNs1842MvpolyPolyStruct310
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMvpolyPolyExpExistsPred : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 (g + r) d e))
  (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (C : ℝ), AnalyticMvpolyPolyStruct h S Γ → IsConnected S → (∀ p ∈ S, sym p.2.1 ∈ absDef_574 g r) →
  (∀ γ ∈ Γ, MatrixLinearNs1276 γ) → (∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖eval p.1 h‖ →
    ∀ i i', |(matrixLinearDef_1370 (sym p.2.1 : ArtinGaloisNs1088 (g + r)) i i').im| ≤ C * R) →
  ∃ 𝔩 : Lie (g + r), (∀ p ∈ S, ∀ q ∈ S, matrixLinearDef_1292 (sym p.2.1 : ArtinGaloisNs1088 (g + r)) - matrixLinearDef_1292 (sym q.2.1 : ArtinGaloisNs1088 (g + r)) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → IsMultiplicativeSpectrumPoint (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, IsTensorLiouvilleExistsPred10 Y →
      A * Y - Y * A = ∑ i, c i • (combinatoricsGraphDef_32 (γ i).1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1 - Y)
end OptimalSubvarieties.MatrixLinearNs1842
