module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem prod_eq_lem_240 (c : ConvexMeasureIncNs g → ℚ) (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s => c s • B s) = (∏ s, c s) • sum_prod_eq_of_mvpoly_poly_lem B := by
  funext x
  simp [sum_prod_eq_of_mvpoly_poly_lem, prod_mul_distrib, mul_sum]

theorem core_arithmetic_eq_of_sum_lem_58 {ι : ConvexMeasureIncNs g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (CoreArithmeticNs2748 → Q) → ℚ) (x : TensorLiouvilleTellNs g → Q) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, sum_prod_eq_of_mvpoly_poly_lem (fun s => B s (i s)) x := by
  simp only [sum_prod_eq_of_mvpoly_poly_lem, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def IsSumProdEqPred8 (a : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q → ℤ) (x : TensorLiouvilleTellNs g → Q) (j : ConvexMeasureIndexNs2 g) : ℤ :=
  ∑ t : Q, if ∀ p, coreArithmeticDef_58 p = j → t = x p then ∏ s, ∏ l, if coreArithmeticDef_1676 s l = j then a s l t else 1 else 0

theorem prod_eq_lem_468 (a : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q → ℤ) (x : TensorLiouvilleTellNs g → Q) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (IsSumProdEqPred8 a x j : ℚ) := by
  simp only [← Int.cast_prod, IsSumProdEqPred8, prod_univ_sum, Fintype.piFinset_univ, sum_prod_eq_of_mvpoly_poly_lem, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ : Finset (ConvexMeasureIndexNs2 g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ : Finset (ConvexMeasureIndexNs2 g)))]
  simp

theorem core_arithmetic_eq_lem_8490 {a a' : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q → ℤ} {x x' : TensorLiouvilleTellNs g → Q} {j : ConvexMeasureIndexNs2 g}
    (ha : ∀ s l, coreArithmeticDef_1676 s l = j → a s l = a' s l) (hx : ∀ p, coreArithmeticDef_58 p = j → x p = x' p) :
    IsSumProdEqPred8 a x j = IsSumProdEqPred8 a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl

noncomputable def IsCardEqPred2 {E : Type} (sz : ConvexMeasureIncNs g → E → ℕ) :
    (∀ w : ConvexMeasureIncNs g × E ⊕ TensorLiouvilleTellNs g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (TensorLiouvilleTellNs g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem core_arithmetic_prop_lem_3230 {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en : E → Bool → CoreArithmeticNs2748) (R : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (sz : ConvexMeasureIncNs g → E → ℕ) (log_height_finrank_log_le_lem_8 : ∀ s i, 0 < sz s i)
    (hR : ∀ s, CoreArithmeticNs1646 (R s) (log_card_sum_eq_lem_8 en fun i => Fin (sz s i))) (π : ConvexMeasureIndexNs2 g → Λ) (hm : TensorLiouvilleTellNs g → Λ) :
    CoreArithmeticNs1646 (push hm (sum_prod_eq_of_mvpoly_poly_lem R))
      (log_card_sum_eq_lem_8 (E := ConvexMeasureIncNs g × E ⊕ TensorLiouvilleTellNs g)
        (Sum.elim (fun w b => π (coreArithmeticDef_1676 w.1 (en w.2 b))) fun e b => cond b (hm e) (π (coreArithmeticDef_58 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).matrix_le_of_card_lem_2
  have : ∀ w : ConvexMeasureIncNs g × E ⊕ TensorLiouvilleTellNs g, Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, log_height_finrank_log_le_lem_8 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 (F := ConvexMeasureIndexNs2 g ⊕ TensorLiouvilleTellNs g) (Sum.elim π hm)
    (fun f x y => f.elim (IsSumProdEqPred8 (fun s l t => a s l t ((IsCardEqPred2 (Q := Q) sz y).1 s)) (IsCardEqPred2 sz y).2)
      fun p => if (IsCardEqPred2 sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine core_arithmetic_eq_lem_8490 (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (IsCardEqPred2 (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      core_arithmetic_eq_of_sum_lem_58]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← prod_eq_lem_468]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))

end CoreArithmeticNs552

end PlacedTensorLiouville
