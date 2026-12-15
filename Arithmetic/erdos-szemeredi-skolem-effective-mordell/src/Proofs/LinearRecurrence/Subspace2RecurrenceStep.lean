module
public import Proofs.CoreArithmetic.Subspace2PositivityThresholdWith

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def linearRecurrenceDef_10 (a init : List ℤ) : ℕ := ((a ++ init).map Int.natAbs).foldr max 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def IsComputableIffPred4 : Prop :=
  IsComputableExistsPred182 → ∀ C : ℕ × ℕ → ℕ, Computable C → IsWittSubspaceEqPred1516 (fun n d => C (n, d)) →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

def IsComputableIffPred2 : Prop :=
  ∀ N : ℕ → ℕ → ℕ, Computable₂ N → PositivityFiniteWith N →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

end Arithmetic2.Roth.Subspace2
