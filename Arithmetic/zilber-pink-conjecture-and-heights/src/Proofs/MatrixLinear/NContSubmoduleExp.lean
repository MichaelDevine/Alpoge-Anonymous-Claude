import Proofs.TensorLiouville.NMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.N
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280 NormedSpace

def IsContSubmoduleExpEqZeroPred : Prop := (∀ (n : ℕ) (A : CoreArithmeticNs1920 n ℝ), (∀ (c : ℝ) v, A *ᵥ v = c • v → exp A *ᵥ v = Real.exp c • v) ∧
    (∀ S : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ), (∀ v ∈ S, A *ᵥ v ∈ S) → ∀ v ∈ S, exp A *ᵥ v ∈ S) ∧ exp A * exp (-A) = 1) ∧
  ∀ D : PolynomialRingsNs280, Continuous (fun Z => exp (ad D.L ℝ Z)) ∧
    ∀ Z, ad D.L ℝ Z ^ 3 = 0 → (exp (ad D.L ℝ Z)).map ofReal = D.e2 (mvpoly_poly_eq_lem_10 Z)
def LT : Prop := ∀ (D : PolynomialRingsNs280) (S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)), (∀ y ∈ D.X, ∀ v, ∃ s ∈ S, matrix_linear_le_of_matrix_lem_2 D ℝ y (v - s) = 0) →
  (∀ y ∈ D.X, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y) ∧
  ∀ p : IsPolynomialRingsEqPred490 D.n ℝ → Prop, (∀ x ∈ D.X, ∀ Z ∈ S, p x → p (exp (ad D.L ℝ Z) *ᵥ x)) → ∀ x ∈ D.X, ∀ y ∈ D.X, p x → p y
def IsMatrixLinearEqPred138 : Prop := PolynomialRingsMapsNs → IsArtinGaloisExistsPred448 → IsAbsExistsPred366 → IsContSubmoduleExpEqZeroPred → LT
def IsInfPlaceExistsPred6 : Prop := ∀ (D : PolynomialRingsNs280), ∀ K ⊆ D.X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D.exp_norm_exists_lem_6 x *ᵥ v
def IsDiffAbsExistsPred : Prop := ∀ (n r : ℕ) (V : ℕ → MatrixLinearNs1520 n) (S : ℕ → IsPolynomialRingsEqPred490 n ℝ) (O : ℕ → Set (IsPolynomialRingsEqPred490 n ℝ)), Monotone V → V 0 = ⊥ →
  (∀ i < r, S i ∈ matrixLinearDef_666 (V (i + 1)) ∧ S i ∉ matrixLinearDef_666 (V i) ∧ O i ∈ 𝓝 (S i)) →
  ∃ (m : ℕ) (N : Fin m → IsPolynomialRingsEqPred490 n ℤ) (k : Fin m → ℕ) (c : Fin m → IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] ℝ), LinearIndependent ℤ N ∧
    (∀ j, k j < r ∧ submoduleDef_248 (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j)) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
      ∀ v ∈ matrixLinearDef_666 (V (k j)), c j v = 0) ∧ ∀ v ∈ matrixLinearDef_666 (V r), v = ∑ j, c j v • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (N j))

end PureShimura.N
