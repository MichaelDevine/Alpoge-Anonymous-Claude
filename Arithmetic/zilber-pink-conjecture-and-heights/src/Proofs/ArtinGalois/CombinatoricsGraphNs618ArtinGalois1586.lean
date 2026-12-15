module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_1586 (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (r : ℕ) : L ≃ₐ[ℚ] L := if r + 1 = R then τ₀ else τ₁

structure Chain2 (g : CoreArithmeticNs2422) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → WittSubspaceNs8 g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  det_deriv_iff_lem : ∀ r τ' i, (S r τ').φ i = 1
  val_le_lem_24 : ∀ r τ' i, (S r τ').f i ≤ n
  core_arithmetic_eq_zero_lem_604 : ∀ τ' i, (S 0 τ').f i = 0
  contNormDef : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  core_arithmetic_eq_lem_6556 : ∀ r < R, ∀ i, (S (r + 1) (artinGaloisDef_1586 R τ₀ τ₁ r)).f i =
    (S r (artinGaloisDef_1586 R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  prop_fld_2104 : ∀ r < R, ∀ τ', τ' ≠ artinGaloisDef_1586 R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def Chain2.mono {g : CoreArithmeticNs2422} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ h_step_hyp_49074 : ℝ} (C : Chain2 g n R τ₀ τ₁ ϑ) (h : ϑ ≤ h_step_hyp_49074) :
    Chain2 g n R τ₀ τ₁ h_step_hyp_49074 :=
  { C with contNormDef := fun r hr => (C.contNormDef r hr).trans h }

end AnalyticZeroFree.Field.Quantitative
