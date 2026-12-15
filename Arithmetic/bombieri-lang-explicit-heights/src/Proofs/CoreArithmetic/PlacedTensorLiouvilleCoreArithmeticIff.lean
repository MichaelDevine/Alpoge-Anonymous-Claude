module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2904

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem core_arithmetic_iff_lem_828 {p : CoreArithmeticNs2748 → Prop} : (∀ l, p l) ↔ p (coreArithmeticDef_2904 0) ∧ p (coreArithmeticDef_2904 1) ∧ p (coreArithmeticDef_2904 2) ∧ p (coreArithmeticDef_2904 3) := by
  simp only [coreArithmeticDef_2904, Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  tauto

theorem card_eq_lem_340 : CoreArithmeticNs3876 coreArithmeticDef_1762 (core_arithmetic_prop_lem_1934 (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  have h : CoreArithmeticNs1646 (core_arithmetic_prop_lem_1934 (A := Y) univ) (log_card_sum_eq_lem_8 (fun i : Fin 3 => coreArithmeticDef_1762 i.castSucc) fun _ => Y) := by
    refine CoreArithmeticNs1646.sub' (fun _ a _ => a) fun z => ?_
    suffices h : (∀ l ∈ univ, ∀ l' ∈ univ, z l = z l') ↔
        ∀ i : Fin 3, z (coreArithmeticDef_1762 i.castSucc false) = z (coreArithmeticDef_1762 i.castSucc true) by
      simp only [core_arithmetic_prop_lem_1934, log_card_sum_eq_lem_8, h]
      congr
    refine ⟨fun h e => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
    have h0 : z (coreArithmeticDef_2904 0) = z (coreArithmeticDef_2904 1) := h 0
    have h1 : z (coreArithmeticDef_2904 2) = z (coreArithmeticDef_2904 3) := h 1
    have h2 : z (coreArithmeticDef_2904 0) = z (coreArithmeticDef_2904 3) := h 2
    have h3 : ∀ l, z l = z (coreArithmeticDef_2904 0) := core_arithmetic_iff_lem_828.2 ⟨rfl, h0.symm, h1.trans h2.symm, h2.symm⟩
    exact fun l _ l' _ => (h3 l).trans (h3 l').symm
  refine h.trans (core_arithmetic_eq_of_card_prod_lem Fin.castSucc fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

theorem card_eq_lem_646 [Nonempty Y] {T : (CoreArithmeticNs2748 → Y) → ℚ} (hT : Integral T) :
    CoreArithmeticNs3876 coreArithmeticDef_1762 T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  have h : CoreArithmeticNs1646 T (log_card_sum_eq_lem_8 (fun i : Fin 4 => coreArithmeticDef_1762 (![0, 1, 2, 2] i)) fun _ => Y) := by
    refine CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 coreArithmeticDef_2904 (fun v x y =>
      ![t fun l => if l.2 then (if l.1 = 0 then y 2 else y 3) else if l.1 = 0 then x else y 0,
        if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] v)
      (fun v x y y' hy => ?_) fun z => ?_
    · fin_cases v
      · simp [hy 0 false rfl, hy 2 false rfl, hy 3 false rfl]
      · simp [hy 0 true rfl]
      · simp [hy 1 false rfl]
      · simp [hy 1 true rfl, hy 2 true rfl, hy 3 true rfl]
    · rw [Fintype.sum_eq_single ![z (coreArithmeticDef_2904 1), z (coreArithmeticDef_2904 2), z (coreArithmeticDef_2904 2), z (coreArithmeticDef_2904 3)], ht]
      · simp only [Fin.prod_univ_four]
        simp only [Matrix.cons_val, and_self, ite_true, Int.cast_one, mul_one]
        exact congrArg (fun w => (t w : ℚ)) (funext (core_arithmetic_iff_lem_828.2 ⟨rfl, rfl, rfl, rfl⟩))
      · intro y hy
        by_contra h0
        simp only [Fin.prod_univ_four, Matrix.cons_val, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
          mul_zero, ite_eq_right_iff, Classical.not_imp] at h0
        obtain ⟨⟨h2, h3⟩, h1, h0, -⟩ := h0
        refine hy (funext fun i => ?_)
        fin_cases i
        exacts [h0, h1, h2.trans h1, h3]
  refine h.trans (core_arithmetic_eq_of_card_prod_lem _ fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

end CoreArithmeticNs552

end PlacedTensorLiouville
