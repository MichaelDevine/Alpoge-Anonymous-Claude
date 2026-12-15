module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart23
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2904Part2

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

variable {Y : Type} [Fintype Y] [DecidableEq Y]
theorem core_arithmetic_iff_lem_828 {p : CoreArithmeticNs2748 → Prop} :
    (∀ l, p l) ↔ p (coreArithmeticDef_2904 0) ∧ p (coreArithmeticDef_2904 1) ∧ p (coreArithmeticDef_2904 2) ∧ p (coreArithmeticDef_2904 3) := by
  simp [Prod.forall, Fin.forall_fin_two, Bool.forall_bool, coreArithmeticDef_2904] <;> tauto

private theorem card_prod_le_lem_2 {k : ℕ} (r : Fin k → Fin 4) (m : Fin 4 → ℕ)
    (hm : ∀ e, (univ.filter fun e' => r e' = e).card = m e) (e : Fin 4) :
    ∏ e' with r e' = e, Fintype.card Y ≤ Fintype.card (Fin (Fintype.card Y ^ m e)) := by
  simp [hm]

theorem card_eq_lem_340 :
    CoreArithmeticNs3876 coreArithmeticDef_1762 (core_arithmetic_prop_lem_1934 (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine CoreArithmeticNs1646.trans ?_ (core_arithmetic_eq_of_card_prod_lem (en := coreArithmeticDef_1762) (A := fun _ => Y)
    (Fin.castSucc : Fin 3 → Fin 4) (card_prod_le_lem_2 _ ![1, 1, 1, 0] (by decide)))
  refine CoreArithmeticNs1646.sub' (fun _ a _ => a) fun x => ?_
  unfold core_arithmetic_prop_lem_1934 log_card_sum_eq_lem_8
  congr 1
  refine propext ⟨fun h _ => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
  have hx : ∀ l, x l = x (coreArithmeticDef_2904 0) :=
    core_arithmetic_iff_lem_828.2 ⟨rfl, (h 0).symm, (h 1).trans (h 2).symm, (h 2).symm⟩
  exact fun u _ v _ => (hx u).trans (hx v).symm

theorem card_eq_lem_646 [Nonempty Y] {T : (CoreArithmeticNs2748 → Y) → ℚ} (hT : Integral T) :
    CoreArithmeticNs3876 coreArithmeticDef_1762 T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine CoreArithmeticNs1646.trans (CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 (en := fun e => coreArithmeticDef_1762 (![0, 1, 2, 2] e)) (A := fun _ => Y)
    coreArithmeticDef_2904 (fun f x y => ![t fun l => cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h => ?_) fun x => ?_)
    (core_arithmetic_eq_of_card_prod_lem (en := coreArithmeticDef_1762) (A := fun _ => Y) ![0, 1, 2, 2]
      (card_prod_le_lem_2 _ ![1, 1, 2, 0] (by decide)))
  · fin_cases f
    · simp [h 0 false rfl, h 2 false rfl, h 3 false rfl]
    · simp [h 0 true rfl]
    · simp [h 1 false rfl]
    · simp [h 1 true rfl, h 2 true rfl, h 3 true rfl]
  rw [ht, Fintype.sum_eq_single ![x (coreArithmeticDef_2904 1), x (coreArithmeticDef_2904 2), x (coreArithmeticDef_2904 2), x (coreArithmeticDef_2904 3)]]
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

end CoreArithmeticNs552

end PlacedTensorLiouville
