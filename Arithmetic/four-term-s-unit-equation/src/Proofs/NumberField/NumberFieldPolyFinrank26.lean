module
public import Proofs.NumberField.NumberFieldPolyFinrank2

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620

open NumberField Module Polynomial

def polyFinrankDef_5 : Prop :=
  ∀ (F : Type) [Field F] (f : F[X]), finrank F f.SplittingField ≤ f.natDegree.factorial

def prodDef_10 : Prop :=
  ∀ (L : Type) [Field L] (k : ℕ) (a : Fin (k + 2) → L), Function.Injective a →
    ∃ ρ : Fin (k + 1) → L, auxDef_1262 ρ ∧ ∃ c : L, c ≠ 0 ∧
      ∀ x : L, ∏ i, (x - a i) = c * prodDef_77 ρ ((x - a 0) / (a 1 - a 0))

def prodDef_52 : Prop :=
  ∀ (L : Type) [Field L] (m : ℕ) (a : Fin (m + 1) → L), Function.Injective a →
    ∃ b : Fin m → L, Function.Injective b ∧ ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ a 0 →
      (∏ i, (x - a i)) * (x - a 0)⁻¹ ^ (m + 1) = c * ∏ j, ((x - a 0)⁻¹ - b j)

def auxDef_6617 : Prop :=
  polyFinrankDef_5 → prodDef_10 → prodDef_52 → (∀ N k e : ℕ, AuxNs5459 N (k + 2) → AuxStruct11 N k e) →
    numberFieldPolyFinrankDef_8

end aux_sym_5167.AuxNs4620
