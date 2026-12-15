import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)

structure MvpolyPolyDerivStruct34 (D : PolynomialRingsNs280) (M : ℕ) (Λ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop where
  polynomial_rings_iff_lem_218 : 0 < k ∧ 0 < M ∧ 3 ∣ M ∧ AbelianHeightsNs16.IsNcardAbsEqZeroPred D M Λ ∧ ∀ i, (fun y => θ y i) ∈ D.IsNormAbsExistsPred8 ∧ AbelianHeightsNs16.CoreArithmeticNs1810 D Λ k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, ConvexMeasureNs1122 (θ y) (θ y') → y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y}
  core_arithmetic_eq_lem_19028 : ∀ y, D.ArtinGaloisNs2220 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  matrix_linear_prop_lem_1924 : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ abelian_heights_le_lem_94 Λ K
def ArtinGaloisStruct120 : Prop := ∀ (D : PolynomialRingsNs280) M Λ k (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ), MvpolyPolyDerivStruct34 D M Λ k θ →
  ∀ W, ConvexMeasureGenNs D M W → MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) W
def IsProdExistsPred6 : Prop := IsMatrixLinearEqPred658 fun D D' E e => ∀ M Λ Λ' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ)
  (θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ), MvpolyPolyDerivStruct34 D M Λ k θ → MvpolyPolyDerivStruct34 D' M Λ' k' θ' → ∃ h_step_hyp_26960, MvpolyPolyDerivStruct34 E M h_step_hyp_26960 (k * k')
    (artin_galois_exists_lem_240 e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def IsMatrixExistsPred190 : Prop := IsMatrixLinearEqPred320 fun _ D ρ π => ∀ T, IsMatrixLinearIffPred100 ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (Λ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) (κ : Type)
  (_ : Fintype κ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ), MvpolyPolyDerivStruct34 D M Λ k θ ∧ ∀ σ y y' u, T.SchemesCurvesNs244 σ y y' u → ∃ A : Matrix κ κ ℂ,
    ∀ x' ∈ D.X, ∃ x, T.IsMatrixLinearExistsPred124 σ u M x x' ∧ ConvexMeasureNs1122 (fun i => σ (θ x i)) (A *ᵥ θ x')
end PureShimura.MatrixLinearNs806
