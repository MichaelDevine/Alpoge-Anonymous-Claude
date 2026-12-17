module
public import Foundations.Finset.FinsetMod11

@[expose] public section

namespace aux_sym_10863
open Finset aux_sym_6343 aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section
variable [Val]

def AuxNs5827 : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → zmodDef k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → zmodDef k), ∃ (pos : ℕ → J → zmodDef k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end aux_sym_10863
