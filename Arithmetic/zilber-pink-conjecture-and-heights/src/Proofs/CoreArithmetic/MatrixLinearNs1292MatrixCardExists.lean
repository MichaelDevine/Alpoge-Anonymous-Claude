import Proofs.MatrixLinear.MatrixLinearNs1292ArtinGaloisNs3068
import Proofs.ArtinGalois.MPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix
open PureShimura.Top (CoreArithmeticNs2402)
open PureShimura.LT.M (ArtinGaloisNs206)
def IsMatrixCardExistsPred2 : Prop := ∀ R (E : CoreArithmeticNs2402) (K : ArtinGaloisNs206 E) (ι : Type) [Fintype ι] [DecidableEq ι], ContainsSpecialLinear R → LinearRecurrenceNs128 R K.a → LinearRecurrenceNs128 R K.b →
  ∃ (β : Matrix ι (Fin (Fintype.card (ι × Fin K.d))) ℂ) (γ : _), LT.M.MatrixLinearNs718 β γ K ∧ CoreArithmeticNs3798 R β ∧ CoreArithmeticNs3798 R γ
def IsCoreArithmeticExistsPred420 (F : Sc) : Prop := ∀ (D : PolynomialRingsNs280) R 𝔱 y (l : IsPolynomialRingsEqPred490 D.n ℚ → ℂ) x (E : CoreArithmeticNs2402), PolynomialRingsNs1906 R D.L → D.ConvexMeasureNs1540 𝔱 y → D.cen 𝔱 = 𝔱 → WittSubspaceNs628 R 𝔱 → x ∉ core_arithmetic_le_lem 𝔱 →
  (∀ a ∈ 𝔱, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) *ᵥ x = l a • x ∧ l a ∈ E) → (∀ a ∈ 𝔱, LinearRecurrenceNs128 R a → PolynomialRingsNs410 (F R) (l a)) ∧
    ∃ s : ℂ, s ≠ 0 ∧ LinearRecurrenceNs128 (F R) (s • x) ∧ ∀ k, (s • x) k ∈ E
end PureShimuraBounds.MatrixLinearNs1292
