import Proofs.MatrixLinear.MatrixLinearNs2372ArtinGaloisNs1088
import Proofs.MatrixLinear.PureShimuraMatrixMatrixSum

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642
open Matrix PureShimura
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 absDef_314 IsSubmoduleEqPred8)

variable {n : ℕ} (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ)

structure CombinatoricsGraphNs30 (g m : ℕ) where
  ρ : Fin n → AbelianHeightsNs14 g ℚ
  z : Fin m → AbelianHeightsNs14 g ℚ
  t : Fin m → ℝ
  τ₀ : ArtinGaloisNs1088 g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  prop_fld_2142 : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  artin_galois_eq_lem_7226 : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  cen : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ absDef_314 g
  artinGaloisDef_132 : IsSubmoduleEqPred8 τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ matrix_linear_nonempty_lem_12 L →
    (∃ g m, Nonempty (CombinatoricsGraphNs30 L J₀ g m)) → SchemesCurvesGaloisNs L J₀ Γ → WellDefined L J₀ Γ ∧
      (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧ AtypFinite L J₀ Γ

end MatrixLinearNs642
