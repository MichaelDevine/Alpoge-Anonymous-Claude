module
public import Foundations.Finset.FinsetMod3

@[expose] public section

namespace aux_sym_10366
open Finset aux_sym_6343
open Classical
noncomputable section

def auxDef_1534 {α : Type} [LinearOrder α] {u : ℕ} (l : zmodDef u × Fin u) (it : zmodDef u → α) (p : zmodDef u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def AuxNs184 {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (zmodDef u × Fin u) → (zmodDef u → α) → Prop
  | [], _ => True
  | l :: aux_sym_2767, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      AuxNs184 key aux_sym_2767 (auxDef_1534 l it)
def listDef_35 : Prop := ∀ u, ∃ ly : List (zmodDef u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : zmodDef u → α, AuxNs184 key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end aux_sym_10366
