import Proofs.Matrix.MatrixDetSubmodule2
import Proofs.Matrix.MatrixDetTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281
open Matrix aux_sym_6671
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5808 auxDef_6068)

variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ)

structure aux_sym_280 (g m : ℕ) where
  ρ : Fin n → AuxNs196 g ℚ
  z : Fin m → AuxNs196 g ℚ
  t : Fin m → ℝ
  τ₀ : aux_sym_3628 g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  fld_2670 : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  aux_sym_7711 : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  aux_sym_5619 : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ aux_sym_5808 g
  aux_sym_822 : auxDef_6068 τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def auxDef_11364 : Prop :=
  ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ aux_sym_8060 L →
    (∃ g m, Nonempty (aux_sym_280 L J₀ g m)) → AuxNs326 L J₀ Γ → auxDef_3 L J₀ Γ ∧
      (∀ V, auxDef_14139 L J₀ Γ V → {W | auxDef_1201 L J₀ Γ V W}.Finite) ∧ auxDef_13087 L J₀ Γ

end aux_sym_2281
