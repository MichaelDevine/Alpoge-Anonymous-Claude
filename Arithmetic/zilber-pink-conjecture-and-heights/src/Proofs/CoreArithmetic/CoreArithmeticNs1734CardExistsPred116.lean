import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ConvexMeasureSitesNs CoreArithmeticNs3878)
open CoreArithmeticNs1450 (PolynomialRingsNs1332)

def IsCardExistsPred116 : Prop := ∀ n₀ : ℕ, IsPrimePrimeExistsPred fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → ArtinGaloisNs1088 e)
  (a : ι → CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)), ConvexMeasureSitesNs p M → (M * N * p) ^ c < s.card → θ ∈ MatrixLinearNs806 D p → (∀ i ∈ s, IsCoreArithmeticExistsPred90 (P i) γ ∧ PolynomialRingsNs6 (P i) ((P i).core_arithmetic_eq_lem_134 θ) ∧
    a i ∈ MatrixLinearNs806 D p ∧ (∀ k, CoreArithmeticNs2324 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ CoreArithmeticNs2324 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ matrix_linear_exists_lem_1216 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.IsAbsExistsPred234 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ PolynomialRingsNs6 ((P i).core_arithmetic_eq_lem_134 η) (P j)
def IsPrimeExistsPred68 : Prop := ∀ D : PolynomialRingsNs280, ∃ (N₀ : ℕ) (𝒮 : Finset (CoreArithmeticNs1920 D.n ℚ)), (∀ P ∈ 𝒮, CoreArithmeticNs3878 N₀ P) ∧ ∀ (p N : ℕ) (a : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)), p.Prime →
  Lie.MatrixLinearNs34 D.L a → CoreArithmeticNs2324 N a → ∃ P ∈ 𝒮, ∃ d α, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α ∧ CoreArithmeticNs2324 1 (a⁻¹ * matrix_linear_prop_lem_860 p (α * P))
def CoreArithmeticNs1060 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 x s, LinearRecurrenceNs158 D 𝔱 x → LinearRecurrenceNs20 D 𝔱 s → ∃ t ∈ 𝔱, s ∈ Algebra.adjoin ℚ {ad D.L ℚ t}

end PureShimura.CoreArithmeticNs1734
