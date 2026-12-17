import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem aux_eq_lem_9617 (top bot : B → σ) (c : B → ℤ) (Z : σ → auxDef_263) (hc : ∀ β, c β = 0) :
    aux_sym_387 (aux_sym_7135 top bot c) Z = Z := by
  funext α ω
  simp [aux_sym_387, aux_sym_7135, hc]

theorem aux_eq_lem_9186 (Z : σ → auxDef_263) (α γ : σ) : aux_sym_6009 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [aux_sym_6009]
  · simp [aux_sym_6009, Function.update_apply, h]

theorem aux_eq_lem_2191 (top bot : B → σ) (hs : AuxNs163 top bot) (c : B → ℤ) (Z : σ → auxDef_263) (β : B) :
    aux_sym_387 (aux_sym_7135 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [aux_sym_387, aux_sym_7135]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem mem_of_finset_lem_44 [DecidableEq B] (top bot : B → σ) (hs : AuxNs163 top bot) (c : B → ℤ) (Z : σ → auxDef_263) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    aux_sym_387 (aux_sym_7135 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      aux_sym_6009 (aux_sym_387 (aux_sym_7135 top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [aux_sym_6009, Function.update_self]
    rw [aux_eq_lem_2191 top bot hs]
    simp only [aux_sym_387, aux_sym_7135]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [aux_sym_6009, Function.update_of_ne hα]
    simp only [aux_sym_387, aux_sym_7135]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have aux_sym_8036 : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, aux_sym_8036]
    · simp [hβ]

theorem finset_eq_lem_85 [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end aux_sym_5167.E.AuxStruct286
