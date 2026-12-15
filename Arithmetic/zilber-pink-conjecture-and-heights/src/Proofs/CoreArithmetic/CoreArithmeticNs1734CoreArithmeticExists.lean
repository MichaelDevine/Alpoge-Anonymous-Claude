import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280

def IsCoreArithmeticExistsPred428 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ Λ (Q : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ Q) Z (ρ : ℝ), AbelianHeightsNs112 e.H e.μ Λ Z → (∀ i, e.v.ν (Z i) ≤ ρ) →
  (p : ℝ)⁻¹ ≤ ρ → ρ ^ (p - 1) < (p : ℝ)⁻¹ → ∃ U ev g, U.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ArtinGaloisNs2082 Q U ∧ Δ.ArtinGaloisNs2186 ρ U ev g ∧
    CoreArithmeticNs3732 e.H e.μ (g⁻¹ * (e.C Δ.h * ex e.H Z))
def IsLogPrimeCardExistsPred6 : Prop := IsPrimePrimeExistsPred fun {D C p _} e _ => ∀ (f : ℕ) y y' u, C.SchemesCurvesNs244 (e.v.σ ^ f) y y' u → ∃ u' ∈ matrix_linear_exists_lem_1216 D p 3, MatrixLinearNs2860 u u'
def IsCardExistsPred14 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ n₀ M N : ℕ, ∃ B, ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → ArtinGaloisNs1088 e)
  (a : ι → CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)), PolynomialRingsNs1684.ConvexMeasureSitesNs p M → B < s.card → θ ∈ MatrixLinearNs806 D p → (∀ i ∈ s, IsCoreArithmeticExistsPred90 (P i) γ ∧ PolynomialRingsNs6 (P i) ((P i).core_arithmetic_eq_lem_134 θ) ∧ a i ∈ MatrixLinearNs806 D p ∧
    (∀ k, CoreArithmeticNs2324 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ CoreArithmeticNs2324 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ matrix_linear_exists_lem_1216 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.IsAbsExistsPred234 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ PolynomialRingsNs6 ((P i).core_arithmetic_eq_lem_134 η) (P j)

end PureShimura.CoreArithmeticNs1734
