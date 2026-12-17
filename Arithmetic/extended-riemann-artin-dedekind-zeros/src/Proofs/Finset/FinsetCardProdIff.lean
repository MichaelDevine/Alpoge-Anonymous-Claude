module

public import Proofs.Finset.FinsetCardSum70
public import Proofs.Topology.FilterDistFinset3

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051

variable {Y : Type} [Fintype Y] [DecidableEq Y]
theorem aux_iff_lem_1648 {p : aux_sym_7379 → Prop} :
    (∀ l, p l) ↔ p (auxDef_14039 0) ∧ p (auxDef_14039 1) ∧ p (auxDef_14039 2) ∧ p (auxDef_14039 3) := by
  simp [Prod.forall, Fin.forall_fin_two, Bool.forall_bool, auxDef_14039] <;> tauto

private theorem aux_sym_1287 {k : ℕ} (r : Fin k → Fin 4) (m : Fin 4 → ℕ)
    (hm : ∀ e, (univ.filter fun e' => r e' = e).card = m e) (e : Fin 4) :
    ∏ e' with r e' = e, Fintype.card Y ≤ Fintype.card (Fin (Fintype.card Y ^ m e)) := by
  simp [hm]

theorem card_lem_79 :
    AuxNs6664 auxDef_8380 (finset_aux (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine AuxNs2818.trans ?_ (of_card_prod_lem (en := auxDef_8380) (A := fun _ => Y)
    (Fin.castSucc : Fin 3 → Fin 4) (aux_sym_1287 _ ![1, 1, 1, 0] (by decide)))
  refine AuxNs2818.sub' (fun _ a _ => a) fun x => ?_
  unfold finset_aux aux_decl_662
  congr 1
  refine propext ⟨fun h _ => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
  have hx : ∀ l, x l = x (auxDef_14039 0) :=
    aux_iff_lem_1648.2 ⟨rfl, (h 0).symm, (h 1).trans (h 2).symm, (h 2).symm⟩
  exact fun u _ v _ => (hx u).trans (hx v).symm

theorem card_lem_166 [Nonempty Y] {T : (aux_sym_7379 → Y) → ℚ} (hT : Integral T) :
    AuxNs6664 auxDef_8380 T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine AuxNs2818.trans (AuxNs2818.of_sum_prod_lem_4 (en := fun e => auxDef_8380 (![0, 1, 2, 2] e)) (A := fun _ => Y)
    auxDef_14039 (fun f x y => ![t fun l => cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h => ?_) fun x => ?_)
    (of_card_prod_lem (en := auxDef_8380) (A := fun _ => Y) ![0, 1, 2, 2]
      (aux_sym_1287 _ ![1, 1, 2, 0] (by decide)))
  · fin_cases f
    · simp [h 0 false rfl, h 2 false rfl, h 3 false rfl]
    · simp [h 0 true rfl]
    · simp [h 1 false rfl]
    · simp [h 1 true rfl, h 2 true rfl, h 3 true rfl]
  rw [ht, Fintype.sum_eq_single ![x (auxDef_14039 1), x (auxDef_14039 2), x (auxDef_14039 2), x (auxDef_14039 3)]]
  · simp only [Fin.prod_univ_four]
    simp
    congr 1
    funext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  · intro y hy
    rw [prod_eq_zero_iff]
    by_contra! h
    have h1 := h 1 (mem_univ _)
    have h2 := h 2 (mem_univ _)
    have h3 := h 3 (mem_univ _)
    simp at h1 h2 h3
    exact hy (funext fun i => by fin_cases i <;> simp [h1, h2, h3])

end AuxNs1051

end aux_sym_4249
