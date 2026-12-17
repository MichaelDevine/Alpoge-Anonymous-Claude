module
public import Proofs.NumberField.NumberFieldPolyFinrank6
public import Mathlib.ModelTheory.Definability

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

inductive AuxInd3 : ℕ → Type
  | succ : AuxInd3 1

inductive AuxInd5 : ℕ → Type
  | coprime : AuxInd5 2

def auxDef_10739 : FirstOrder.Language where
  Functions := AuxInd3
  Relations := AuxInd5

instance h_step_22110 : auxDef_10739.Structure ℕ where
  funMap := fun {n} f v => match n, f, v with
    | _, AuxInd3.succ, v => v 0 + 1
  RelMap := fun {n} r v => match n, r, v with
    | _, AuxInd5.coprime, v => Nat.Coprime (v 0) (v 1)

def auxDef_13569 : Prop :=
  (∅ : Set ℕ).Definable auxDef_10739 {v : Fin 3 → ℕ | v 0 + v 1 = v 2} ∧
    (∅ : Set ℕ).Definable auxDef_10739 {v : Fin 3 → ℕ | v 0 * v 1 = v 2}

def auxDef_746 : Prop :=
  (∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, aux_sym_9553 (x + i) = aux_sym_9553 (y + i)) → x = y) →
    auxDef_13569

def listProdDef_8 : Prop :=
  {n : ℕ | ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) ∧ (l.map Nat.factorial).prod = n.factorial}.Finite

def auxDef_12369 : Prop := polyEvalDef_38 → listProdDef_8

end AuxNs3019
