module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsRootsHyperbolic

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField Module Polynomial

def FinrankNatDegStruct : Prop :=
  ∀ (F : Type) [Field F] (f : F[X]), finrank F f.SplittingField ≤ f.natDegree.factorial

def InjProdStruct : Prop :=
  ∀ (L : Type) [Field L] (k : ℕ) (a : Fin (k + 2) → L), Function.Injective a →
    ∃ ρ : Fin (k + 1) → L, IsInjEqPred ρ ∧ ∃ c : L, c ≠ 0 ∧
      ∀ x : L, ∏ i, (x - a i) = c * prodDef_158 ρ ((x - a 0) / (a 1 - a 0))

def InjProdStruct2 : Prop :=
  ∀ (L : Type) [Field L] (m : ℕ) (a : Fin (m + 1) → L), Function.Injective a →
    ∃ b : Fin m → L, Function.Injective b ∧ ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ a 0 →
      (∏ i, (x - a i)) * (x - a 0)⁻¹ ^ (m + 1) = c * ∏ j, ((x - a 0)⁻¹ - b j)

def IsCoreArithmeticEqPred1394 : Prop :=
  FinrankNatDegStruct → InjProdStruct → InjProdStruct2 → (∀ N k e : ℕ, Hyperbolic N (k + 2) → MatrixLinearNs30 N k e) →
    IsFinrankNcardNatDegExistsPred

end Arithmetic2.AbelianHeightsRootsNs
