import Proofs.PolynomialRings.UMatrixLinearExists
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs3740.U
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open MvPolynomial (eval) in
def PolynomialRingsNs986 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 56) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => ∀ (D : PolynomialRingsNs280) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D 1 r τ B q →
  CoreArithmeticNs1748 D 1 τ p b 𝒥 → MatrixLinearNs2340 g M b → ConvexMeasureCellNs8 D Γ Y → CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → let z := fun y => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * (3 * d)) (τ y)
  IsMvpolyPolyDerivExistsPred12 D.X z (W.deriv_eq_zero_lem D) ∧ ∀ k f, CoreArithmeticStepNs2 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
theorem PolynomialRingsNs986.core_arithmetic_eq_lem_15082 : PolynomialRingsNs986  → IsPolynomialRingsLtPred152  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance PolynomialRingsNs986.coe : Coe (PolynomialRingsNs986 ) (IsPolynomialRingsLtPred152 ) := ⟨PolynomialRingsNs986.core_arithmetic_eq_lem_15082⟩
end PureShimura.CoreArithmeticNs3740.U
