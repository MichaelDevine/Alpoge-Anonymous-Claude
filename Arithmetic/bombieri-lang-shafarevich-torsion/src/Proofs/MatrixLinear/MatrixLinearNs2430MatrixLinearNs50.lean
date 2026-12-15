import Mathlib

namespace MatrixLinearNs2430

open RealInnerProductSpace

structure MatrixLinearNs50 (R V : Type) [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  embed : R →+ V
  action : R →+ V →ₗ[ℝ] V
  adjoint : R → R
  prop_fld_1438 : ∀ a b, embed (a * b) = action a (embed b)
  prop_fld_2100 : ∀ a u v, ⟪action a u, v⟫ = ⟪u, action (adjoint a) v⟫
  prop_fld_1990 : ∀ a b x, ⟪embed (a * x), embed b⟫ = ⟪embed a, embed (b * adjoint x)⟫
  norm_le_fld : ∀ a v, ‖action a v‖ ≤ ‖embed a‖ * ‖v‖
  integral : ∀ a b, ∃ z : ℤ, ⟪embed a, embed b⟫ = z
  injective : Function.Injective embed

def PolynomialRingsNs68 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] (ι : M →+ V) : Prop := ∀ m ≠ 0, 1 ≤ ‖ι m‖

structure MatrixLinearNs1890 {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : M →+ V) (x : κ → M)
    (ρ : ℕ) : Prop where
  independent : LinearIndependent ℝ fun k => ι (x k)
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ m, ι m ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  short : ∀ k, ‖ι (x k)‖ ≤ ρ

end MatrixLinearNs2430
