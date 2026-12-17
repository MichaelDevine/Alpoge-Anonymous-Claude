module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def ringHomComplexDef_2 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] (σ₁ σ₂ : L →+* ℂ),
    ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (σ₁ x) = σ₂ x

def AuxNs6855 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → auxDef_9115 p n s k → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → ∀ x : Fin 3 → ZMod p,
      ∃ f : ModularForm (Gamma p) k, (∀ τ, f τ = aux_sym_4133 κ s τ x) ∧
        (∀ m, ∃ a : ℤ, (qExpansion p f).coeff m = a) ∧
        (∀ m < (n + s * p) / 24, (qExpansion p f).coeff m = 0) ∧
        (qExpansion p f).coeff ((n + s * p) / 24) =
          ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def auxDef_3147 : Prop := matrixZmodPrimeDef_13 → AuxNs6855

end aux_sym_5167.AuxNs105.aux_sym_66
