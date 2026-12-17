module
public import Proofs.NumberField.NumberFieldEventuallyFilter

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def aux_sym_9667 (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def aux_sym_9754 (a init : List ℤ) (m : ℕ) : ℤ := ((aux_sym_9667 a)^[m] init).headD 0

def listDef_12 (a init : List ℤ) : ℕ := ((a ++ init).map Int.natAbs).foldr max 0

def IsSimpleListInternal (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly_2 fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly_2 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def computableListDef_7 : Prop :=
  computableDef_159 → ∀ C : ℕ × ℕ → ℕ, Computable C → auxDef_13448 (fun n d => C (n, d)) →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleListInternal a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ aux_sym_9754 a init m)

def computableListDef_3 : Prop :=
  ∀ N : ℕ → ℕ → ℕ, Computable₂ N → PositivityFiniteWithInternal N →
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleListInternal a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ aux_sym_9754 a init m)

end aux_sym_5167.AuxNs191.AuxNs380
