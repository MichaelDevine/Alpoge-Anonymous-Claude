import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.PolynomialRings.ConvexMeasureNs1604MvpolyPolyIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs228
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832

structure CoreArithmeticNs4008 {G ι : Type} [Group G] (Γ Δ 𝒦 : Subgroup G) (𝒥 : ℕ → Subgroup G) (δ : ι → G) : Prop where
  inf : Δ ⊓ 𝒦 = Γ
  mem : ∀ i, δ i ∈ 𝒦
  matrix_linear_prop_lem_2132 : Antitone 𝒥 ∧ ∀ j, 𝒥 j ≤ 𝒦 ∧ ∀ k ∈ 𝒦, ∀ a ∈ 𝒥 j, k * a * k⁻¹ ∈ 𝒥 j
  abelian_heights_le_lem_94 : ∀ i, ∀ η ∈ Δ, (∀ j, ∃ a ∈ Γ ⊓ 𝒥 j, δ i * (a * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ
  convexMeasureDef_476 : ∀ η ∈ Δ, ∀ j, ∃ j', ∀ a ∈ 𝒥 j', η * a * η⁻¹ ∈ 𝒥 j
  fin : ∀ j, ∃ N, 0 < N ∧ ∀ i, δ i ^ N ∈ 𝒥 j
  int : ∀ η ∈ Δ, ∀ η' ∈ Δ, ∀ N, 0 < N → ∃ j, ∀ γ ∈ Γ, ∀ s, s = η' * γ * η → (∀ i, δ i ^ N * s * (δ i ^ N)⁻¹ * s⁻¹ ∈ 𝒥 j) →
    ∀ i (l : ℕ), η * ((δ i ^ l)⁻¹ * s) * η⁻¹ ∈ 𝒦 → s ∈ 𝒦
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ i N, 0 < N → ∃ η ∈ Δ, η * δ i ^ N * η⁻¹ ∉ 𝒦
def IsCoreArithmeticExistsPred392 : Prop := IsArtinGaloisEqPred2076 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ Δ, ConvexMeasureNs1988 p r x s δ Φ φ → m.WittSubspaceNs42 AlgebraicNumbers x → CoreArithmeticNs2718 m V Δ → m.Γ ≤ Δ →
  (∀ i, ∀ η ∈ Δ, (∃ γ ∈ m.Γ, δ i * (γ * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ m.Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ) → CoreArithmeticNs3878 m V Δ x ∨ ∃ i N, 0 < N ∧
    ∀ η a : ℕ → T.G, (∀ k, η k ∈ Δ ∧ a k ∈ m.Γ ∧ η (k + 1) = δ i * (a k * η k) * (δ i)⁻¹) → m.MatrixLinearNs774 V m.Γ (η N • x) (η 0 • x)
def ConvexMeasureNs670 : Prop := IsArtinGaloisEqPred2076 fun _ m _ V p _ _ _ _ r _ => m.IsDiffMatrixExistsPred6 V → ∀ s g Φ φ A y y', CombinatoricsGraphNs812 p s g Φ r r φ → primeDef_258 m m g⁻¹ ≤ p + 1 → ConvexMeasureSitesNs m A → m.SchemesCurvesNs856 V A →
  (∀ a ∈ A, g * a * g⁻¹ ∈ m.Γ → g * a * g⁻¹ ∈ A) → m.WittSubspaceNs42 AlgebraicNumbers y → m.WittSubspaceNs42 AlgebraicNumbers y' → m.MatrixLinearNs774 V A y y' → m.ArtinGaloisNs1088 V (s • g • y) →
    m.ArtinGaloisNs1088 V (s • g • y') → m.MatrixLinearNs774 V A (s • g • y) (s • g • y')
def MvpolyPolyStruct118 : Prop := IsArtinGaloisEqPred2076 fun _ m _ V p _ _ _ _ r _ => m.IsDiffMatrixExistsPred6 V → ∀ x s δ Φ φ Δ 𝒦 𝒥, ConvexMeasureNs1988 p r x s δ Φ φ → m.WittSubspaceNs42 AlgebraicNumbers x → CoreArithmeticNs2718 m V Δ →
  CoreArithmeticNs4008 m.Γ Δ 𝒦 𝒥 δ → (∀ i, primeDef_258 m m (δ i)⁻¹ ≤ p + 1) → (∀ j, ConvexMeasureSitesNs m (m.Γ ⊓ 𝒥 j) ∧ m.SchemesCurvesNs856 V (m.Γ ⊓ 𝒥 j)) → CoreArithmeticNs3878 m V Δ x
def IsPolynomialRingsIffPred : Prop := ComplexAnalyticNs36 fun _ 𝔱 ρ M T o m => ComplexAnalyticNs6 fun r _ => PolynomialRingsNs402 fun p v => ∀ (δ : Fin T.n → T.G) Δ, PolynomialRingsNs712 o (IsArtinGaloisExistsPred490 _ r M) Δ →
  (∀ j, CoreArithmeticNs3762.WittSubspaceNs24 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, CoreArithmeticNs4008 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, ConvexMeasureSitesNs m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ

end PureShimura.MatrixLinearNs228
