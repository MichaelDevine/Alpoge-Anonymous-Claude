import Proofs.ArtinGalois.CoreArithmeticNs3762MatrixDetStruct4
import Proofs.CoreArithmetic.CoreArithmeticNs3762DisjointExistsPred12

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : CoreArithmeticNs226 p) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (s : WittSubspaceNs8) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l)
  (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M)) (Φ : ∀ {M} (a : ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R)
def IsCoreArithmeticIffPred42 : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), Lift a φ →
  ∃ g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def MatrixLinearNs1282 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.IsValLtPred4 σ ∨ v.ArtinGaloisNs1728 σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : CoreArithmeticNs1920 s.N ℂ), ArtinGaloisNs3002 D D d α → a.ArtinGaloisNs2186 x y E → b.ArtinGaloisNs2186 x₁ (mvpoly_poly_eq_lem_4 α y) E₁ → C.SchemesCurvesNs244 σ y y' u →
    C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 β y') u₁ → CoreArithmeticNs2200 u u₁ α β → a.ArtinGaloisNs2186 (σ'.comp x) y' E' → b.ArtinGaloisNs2186 (σ'.comp x₁) (mvpoly_poly_eq_lem_4 β y') E₁' →
    E₁ * coeff_deg_sum_mem_lem α = k * E → E₁' * coeff_deg_sum_mem_lem β = k.map σ * E'
def IsArtinGaloisExistsPred360 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V) M, v.IsValLtPred4 σ → (∀ x, (σ' x : ℂ) = σ x) →
  ∀ a ∈ 𝒜 M, ∀ a' ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ b' ∈ 𝒜 M, ∀ (ι : b.R ≃+* a.R) (ι' : b'.R ≃+* a'.R),
  (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) → (∀ i, ι' (b'.t i) = a'.t i ∧ ∀ c, ι' (b'.A i c) = a'.A i c) →
  ∀ u₀ h_step_hyp_4734, (∀ x y E y' u, a.ArtinGaloisNs2186 x y E → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) u₀ → ∃ E', b.ArtinGaloisNs2186 ((σ'.comp x).comp ι.toRingHom) y' E') →
  (∀ x y E y' u, a'.ArtinGaloisNs2186 x y E → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) h_step_hyp_4734 → ∃ E', b'.ArtinGaloisNs2186 ((σ'.comp x).comp ι'.toRingHom) y' E') →
  ∀ d α β x y E x' E' y₁ u u' E₁ E₁' (Γ : CoreArithmeticNs1920 s.N ℂ), ArtinGaloisNs3002 D D d α → a.ArtinGaloisNs2186 x y E → a'.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E' → C.SchemesCurvesNs244 σ y y₁ u →
    C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 β y₁) u' → CoreArithmeticNs2200 u u' α β → MatrixLinearNs774 M (u M) u₀ → MatrixLinearNs774 M (u' M) h_step_hyp_4734 →
    b.ArtinGaloisNs2186 ((σ'.comp x).comp ι.toRingHom) y₁ E₁ → b'.ArtinGaloisNs2186 ((σ'.comp x').comp ι'.toRingHom) (mvpoly_poly_eq_lem_4 β y₁) E₁' →
    E' * coeff_deg_sum_mem_lem α = Γ * E → E₁' * coeff_deg_sum_mem_lem β = Γ.map σ * E₁
structure ArtinGaloisStruct562 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (MatrixDetStruct4 C s K N)) (c : IsPolynomialRingsEqPred490 D.n ℝ) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop
    extends ArtinGaloisStruct564 C s v H 𝒢 δ 𝒜 Φ where
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → ArtinGaloisNs3002 D D d α → a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  MatrixLinearStruct286 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → CoreArithmeticNs3732 (Φ a φ) → Nat.Coprime d p → ArtinGaloisNs3002 D D d β → a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 β c) E →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β', ArtinGaloisNs3002 D D d β' ∧ δ * matrixMatrixDef_106 γ.1 * β = β' * δ ∧ ArtinGaloisNs1958 a a p φ (Φ a φ) (δ * matrixMatrixDef_106 γ.1) x (mvpoly_poly_eq_lem_4 β c)
  inr : IsCoreArithmeticIffPred42 v C s H 𝒜 Φ
  sg : MatrixLinearNs1282 v C s 𝒜
  h_step_hyp_29908 : IsArtinGaloisExistsPred360 v C s 𝒜
  tg : PolynomialRingsNs1370 𝒜
  polynomial_rings_iff_of_mvpoly_poly_lem_42 : IsIdealCoprimeExistsPred 𝒜
def IsPrimeValExistsPred (S : WittSubspaceNs1120) : Prop := ∀ D c 𝔱, ContainsSpecialLinear D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), s.L = H.L ∧ MatrixLinearNs1452.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ CoreArithmeticNs912 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, ArtinGaloisStruct562 v (S.C D) s H 𝒜 Φ 𝒢 c δ))

end PureShimura.CoreArithmeticNs3762
