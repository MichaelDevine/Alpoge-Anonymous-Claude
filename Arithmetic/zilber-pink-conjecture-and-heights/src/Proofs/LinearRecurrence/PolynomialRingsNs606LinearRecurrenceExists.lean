import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix
open W (IsPolynomialRingsNeZeroPred)
open PureShimura.Lie (matrix_linear_le_of_matrix_lem_2)
def IsLinearRecurrenceExistsPred18 : Prop := MatrixLinearStruct36 fun {n} L K _ I => ∀ h_step_hyp_13098, ∀ a ∈ I, ∀ h h_step_hyp_41076, WittSubspaceNs20 L I h_step_hyp_13098 a h h_step_hyp_41076 → ∀ b ∈ h_step_hyp_13098, ∃ x ∈ matrix_linear_eq_lem_3254 L I a, ∀ (m : ℕ)
  (ρ : IsPolynomialRingsEqPred490 n K →ₗ[K] CoreArithmeticNs1920 m K), (∀ u v, ρ (matrix_linear_le_of_matrix_lem_2 L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def IsPrimeExistsPred16 : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] (ε : CoreArithmeticNs1920 D.n (IsAbsIffPred30 l)) h_step_hyp_13098, ∀ a ∈ LinearMap.range ε.mulVecLin, ∀ h h_step_hyp_41076, ∀ y ∈ D.X,
  IsPolynomialRingsNeZeroPred D → (¬ ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) → MatrixLinearNs120 D ε → WittSubspaceNs20 D.L (LinearMap.range ε.mulVecLin) h_step_hyp_13098 a h h_step_hyp_41076 →
  IsLinearRecurrenceExistsPred56 D y ε h_step_hyp_13098 → Pair D.L (LinearMap.range ε.mulVecLin) a h_step_hyp_41076
end PureShimura.PolynomialRingsNs606
