module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly57

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def PositivityThresholdWithInternal (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrenceInternal k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWithInternal (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrenceInternal k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def AuxNs4169 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  auxDef_4331 A → auxDef_13448 C →
    PositivityThresholdWithInternal (finsetDef_329 A C) ∧ PositivityFiniteWithInternal (finsetDef_59 A C)

def computableDef_29 : Prop :=
  computableDef_159 → ∀ C : ℕ × ℕ → ℕ, Computable C → auxDef_13448 (fun n d => C (n, d)) →
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWithInternal N ∧
      PositivityFiniteWithInternal N'

end aux_sym_5167.AuxNs191.AuxNs380
