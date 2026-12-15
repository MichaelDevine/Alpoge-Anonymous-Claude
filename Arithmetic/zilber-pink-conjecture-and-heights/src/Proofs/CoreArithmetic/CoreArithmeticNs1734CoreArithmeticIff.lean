import Proofs.SchemesCurves.CoreArithmeticNs3762MatrixLinearNs510

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix
variable {p : ℕ} [Fact p.Prime] (v : CoreArithmeticNs3762.CoreArithmeticNs226 p) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (s : CoreArithmeticNs3762.WittSubspaceNs8) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l)
  (𝒜 : ∀ M, Set (CoreArithmeticNs3762.ComplexAnalyticNs64 v C s M)) (Φ : ∀ {M} (a : CoreArithmeticNs3762.ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R)
def IsCoreArithmeticIffPred42 : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), CoreArithmeticNs3762.Lift a φ →
  ∃ g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def MatrixLinearNs1282 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.IsValLtPred4 σ ∨ v.ArtinGaloisNs1728 σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : CoreArithmeticNs1920 s.N ℂ), CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → a.ArtinGaloisNs2186 x y E → b.ArtinGaloisNs2186 x₁ (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y) E₁ → C.SchemesCurvesNs244 σ y y' u →
    C.SchemesCurvesNs244 σ (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y) (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y') u₁ → CoreArithmeticNs2200 u u₁ α β → a.ArtinGaloisNs2186 (σ'.comp x) y' E' → b.ArtinGaloisNs2186 (σ'.comp x₁) (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y') E₁' →
    E₁ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = k * E → E₁' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem β = k.map σ * E'
def IsCoprimeExistsPred10 (D : PolynomialRingsNs280) (p : ℕ) : Prop := ∀ d α, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α → ∃ d' α' j β, Nat.Coprime d' p ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D d' α' ∧
  CoreArithmeticNs3762.ArtinGaloisNs3002 D D (p ^ j) β ∧ CoreArithmeticNs3762.Eqv p 3 β 1 ∧ α = α' * β
end PureShimura.CoreArithmeticNs1734
