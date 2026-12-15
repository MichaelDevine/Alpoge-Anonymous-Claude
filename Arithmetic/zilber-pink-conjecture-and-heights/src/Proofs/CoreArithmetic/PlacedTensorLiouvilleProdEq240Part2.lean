module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart23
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

theorem core_arithmetic_eq_of_sum_lem_58 {ι : ConvexMeasureIncNs g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (CoreArithmeticNs2748 → Q) → ℚ)
    (x : TensorLiouvilleTellNs g → Q) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, sum_prod_eq_of_mvpoly_poly_lem (fun s => B s (i s)) x := by
  simp only [sum_prod_eq_of_mvpoly_poly_lem, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

def IsSumProdEqPred8 (a : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q → ℤ) (x : TensorLiouvilleTellNs g → Q) (j : ConvexMeasureIndexNs2 g) : ℤ :=
  ∑ t : Q, if ∀ p, coreArithmeticDef_58 p = j → t = x p then ∏ s, ∏ l, if coreArithmeticDef_1676 s l = j then a s l t else 1 else 0

theorem prod_eq_lem_468 (a : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q → ℤ) (x : TensorLiouvilleTellNs g → Q) :
    sum_prod_eq_of_mvpoly_poly_lem (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (IsSumProdEqPred8 a x j : ℚ) := by
  simp only [IsSumProdEqPred8, Int.cast_sum, Int.cast_ite, Int.cast_prod, Int.cast_one, Int.cast_zero,
    prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, sum_prod_eq_of_mvpoly_poly_lem]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  · exact propext ⟨fun h j _ p hp => hp ▸ h p, fun h p => h _ (mem_univ _) p rfl⟩
  · simp [prod_comm (s := (univ : Finset (ConvexMeasureIndexNs2 g)))]

theorem core_arithmetic_eq_lem_8490 {a a' : ConvexMeasureIncNs g → CoreArithmeticNs2748 → Q → ℤ} {x x' : TensorLiouvilleTellNs g → Q} {j : ConvexMeasureIndexNs2 g}
    (ha : ∀ s l, coreArithmeticDef_1676 s l = j → a s l = a' s l) (hx : ∀ p, coreArithmeticDef_58 p = j → x p = x' p) :
    IsSumProdEqPred8 a x j = IsSumProdEqPred8 a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall_congr' fun p => forall_congr' fun hp => by
    rw [hx p hp]) (prod_congr rfl fun s _ => prod_congr rfl fun l _ => ?_) rfl
  split_ifs with h <;> simp [ha s l, h]

noncomputable def IsCardEqPred2 {E : Type} (sz : ConvexMeasureIncNs g → E → ℕ) :
    (∀ w : ConvexMeasureIncNs g × E ⊕ TensorLiouvilleTellNs g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w))
      ≃ (∀ s i, Fin (sz s i)) × (TensorLiouvilleTellNs g → Q) where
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

theorem core_arithmetic_prop_lem_3230 {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → CoreArithmeticNs2748) (R : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (sz : ConvexMeasureIncNs g → E → ℕ)
    (log_height_finrank_log_le_lem_8 : ∀ s i, 0 < sz s i) (hR : ∀ s, CoreArithmeticNs1646 (R s) (log_card_sum_eq_lem_8 en fun i => Fin (sz s i)))
    (π : ConvexMeasureIndexNs2 g → Λ) (hm : TensorLiouvilleTellNs g → Λ) :
    CoreArithmeticNs1646 (push hm (sum_prod_eq_of_mvpoly_poly_lem R))
      (log_card_sum_eq_lem_8 (E := ConvexMeasureIncNs g × E ⊕ TensorLiouvilleTellNs g)
        (Sum.elim (fun w b => π (coreArithmeticDef_1676 w.1 (en w.2 b))) fun e b => cond b (hm e) (π (coreArithmeticDef_58 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  have : ∀ w : ConvexMeasureIncNs g × E ⊕ TensorLiouvilleTellNs g,
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, log_height_finrank_log_le_lem_8 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  choose a ha hR using fun s => (hR s).matrix_le_of_card_lem_2
  refine CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 (Sum.elim π hm)
    (Sum.elim (fun j _ y => IsSumProdEqPred8 (fun s l t => a s l t ((IsCardEqPred2 sz y).1 s))
      (IsCardEqPred2 sz y).2 j) fun p x y => if (IsCardEqPred2 sz y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · exact core_arithmetic_eq_lem_8490 (fun s l hl => funext fun t => ha s l t _ _ fun i b hi =>
        hy (.inl (s, i)) b (by simp [hi, hl]))
        fun p hp => congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · simp only [Sum.elim_inr]
      rw [show (IsCardEqPred2 sz y).2 p = (IsCardEqPred2 sz y').2 p from
        congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl)]
  · intro z
    rw [← (IsCardEqPred2 sz).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    rw [show R = fun s x => ∑ y, ∏ l, (a s l (x l) y : ℚ) from funext fun s => funext (hR s),
      push, core_arithmetic_eq_of_sum_lem_58]
    refine sum_congr rfl fun artinGaloisDef_1116 _ => ?_
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp [prod_eq_lem_468 (fun s l t => a s l t (artinGaloisDef_1116 s))]
    · intro coreArithmeticDef_1180 hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]

end CoreArithmeticNs552

end PlacedTensorLiouville
