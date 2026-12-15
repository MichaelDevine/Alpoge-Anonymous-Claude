import Proofs.LinearRecurrence.PureShimuraSubmodule162

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
namespace F

def IsLinIndepCardExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) U y, 0 < M → 3 ∣ M → D.ArtinGaloisNs1668 U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ArtinGaloisNs1316 M w (f i)) → (LinearIndependent ℂ fun i (x : D.submoduleAbsDef U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.finrankDef_12 U y
def IsDiffExistsPred10 : Prop := ∀ (D : PolynomialRingsNs280) U y, D.ArtinGaloisNs1668 U y → ∃ (Φ : (Fin (D.finrankDef_12 U y) → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.submoduleAbsDef U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def IsContClosedEqPred : Prop := ∀ D : PolynomialRingsNs280, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def IsDiffCardNormEqZeroPred : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K
def IsMvpolyPolyExistsPred100 : Prop := IsZetaLseriesLtPred2 fun D _ κ _ θ => ∀ U y c₀, D.ArtinGaloisNs1668 U y → ∀ q : Fin (D.finrankDef_12 U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.finrankDef_12 U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.submoduleAbsDef U y, θ x c₀ ≠ 0 → eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ x) (aeval q R) = 0
end F

end PureShimura
