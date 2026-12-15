module
public import Proofs.ArtinGalois.Subspace2FinrankStruct34

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def PolynomialRingsNs1430 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  IsWittSubspaceLePred78 A → IsWittSubspaceEqPred1516 C →
    PositivityThresholdWith (linearRecurrenceDef_170 A C) ∧ PositivityFiniteWith (linearRecurrenceDef_22 A C)

def IsComputableExistsPred36 : Prop :=
  IsComputableExistsPred182 → ∀ C : ℕ × ℕ → ℕ, Computable C → IsWittSubspaceEqPred1516 (fun n d => C (n, d)) →
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith N ∧
      PositivityFiniteWith N'

end Arithmetic2.Roth.Subspace2
