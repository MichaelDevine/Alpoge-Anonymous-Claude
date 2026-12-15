module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def CoreArithmeticStruct24 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] (σ₁ σ₂ : L →+* ℂ),
    ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (σ₁ x) = σ₂ x

def CoreArithmeticNs3986 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → ∀ x : Fin 3 → ZMod p,
      ∃ f : ModularForm (Gamma p) k, (∀ τ, f τ = contDef_28 κ s τ x) ∧
        (∀ m, ∃ a : ℤ, (qExpansion p f).coeff m = a) ∧
        (∀ m < (n + s * p) / 24, (qExpansion p f).coeff m = 0) ∧
        (qExpansion p f).coeff ((n + s * p) / 24) =
          ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def IsCoreArithmeticEqPred660 : Prop := IsMatrixPrimeZmodExistsPred6 → CoreArithmeticNs3986

end Arithmetic2.Variants.MatrixLinearNs12
