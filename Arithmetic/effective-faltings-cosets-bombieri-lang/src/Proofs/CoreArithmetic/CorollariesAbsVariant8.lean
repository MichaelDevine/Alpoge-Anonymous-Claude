module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7
public import Mathlib.ModelTheory.Definability

@[expose] public section

namespace Corollaries

open AbcStatement

inductive AbsVariant8 : ℕ → Type
  | succ : AbsVariant8 1

inductive AbsVariant12 : ℕ → Type
  | coprime : AbsVariant12 2

def coreArithmeticDef_2242 : FirstOrder.Language where
  Functions := AbsVariant8
  Relations := AbsVariant12

instance h_step_hyp_24972 : coreArithmeticDef_2242.Structure ℕ where
  funMap := fun {n} f v => match n, f, v with
    | _, AbsVariant8.succ, v => v 0 + 1
  RelMap := fun {n} r v => match n, r, v with
    | _, AbsVariant12.coprime, v => Nat.Coprime (v 0) (v 1)

def IsAbsEqPred54 : Prop :=
  (∅ : Set ℕ).Definable coreArithmeticDef_2242 {v : Fin 3 → ℕ | v 0 + v 1 = v 2} ∧
    (∅ : Set ℕ).Definable coreArithmeticDef_2242 {v : Fin 3 → ℕ | v 0 * v 1 = v 2}

def IsCoreArithmeticExistsPred40 : Prop :=
  (∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, naturalRadical (x + i) = naturalRadical (y + i)) → x = y) →
    IsAbsEqPred54

def IsAbsExistsPred354 : Prop :=
  {n : ℕ | ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) ∧ (l.map Nat.factorial).prod = n.factorial}.Finite

def IsCoreArithmeticEqPred2652 : Prop := IsSeparableNatDegAbsExistsPred8 → IsAbsExistsPred354

end Corollaries
