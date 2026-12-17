module

public import Proofs.Finset.FinsetCardSum70
public import Proofs.Topology.FilterDistFinset2

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem prod_eq_lem_70 (c : AuxNs2966 g → ℚ) (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) :
    aux_decl_423 (fun s => c s • B s) = (∏ s, c s) • aux_decl_423 B := by
  funext x
  simp [aux_decl_423, prod_mul_distrib, mul_sum]

theorem sum_eq_lem_696 {ι : AuxNs2966 g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (aux_sym_7379 → Q) → ℚ)
    (x : aux_sym_340 g → Q) :
    aux_decl_423 (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, aux_decl_423 (fun s => B s (i s)) x := by
  simp only [aux_decl_423, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

def sumProdDef_16 (a : AuxNs2966 g → aux_sym_7379 → Q → ℤ) (x : aux_sym_340 g → Q) (j : AuxNs4045 g) : ℤ :=
  ∑ t : Q, if ∀ p, auxDef_172 p = j → t = x p then ∏ s, ∏ l, if auxDef_7949 s l = j then a s l t else 1 else 0

theorem prod_eq_lem_134 (a : AuxNs2966 g → aux_sym_7379 → Q → ℤ) (x : aux_sym_340 g → Q) :
    aux_decl_423 (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (sumProdDef_16 a x j : ℚ) := by
  simp only [sumProdDef_16, Int.cast_sum, Int.cast_ite, Int.cast_prod, Int.cast_one, Int.cast_zero,
    prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, aux_decl_423]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  · exact propext ⟨fun h j _ p hp => hp ▸ h p, fun h p => h _ (mem_univ _) p rfl⟩
  · simp [prod_comm (s := (univ : Finset (AuxNs4045 g)))]

theorem aux_eq_lem_5452 {a a' : AuxNs2966 g → aux_sym_7379 → Q → ℤ} {x x' : aux_sym_340 g → Q} {j : AuxNs4045 g}
    (ha : ∀ s l, auxDef_7949 s l = j → a s l = a' s l) (hx : ∀ p, auxDef_172 p = j → x p = x' p) :
    sumProdDef_16 a x j = sumProdDef_16 a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall_congr' fun p => forall_congr' fun hp => by
    rw [hx p hp]) (prod_congr rfl fun s _ => prod_congr rfl fun l _ => ?_) rfl
  split_ifs with h <;> simp [ha s l, h]

noncomputable def cardDef_29 {E : Type} (sz : AuxNs2966 g → E → ℕ) :
    (∀ w : AuxNs2966 g × E ⊕ aux_sym_340 g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w))
      ≃ (∀ s i, Fin (sz s i)) × (aux_sym_340 g → Q) where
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

theorem card_lem_133 {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → aux_sym_7379) (R : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (sz : AuxNs2966 g → E → ℕ)
    (aux_sym_2965 : ∀ s i, 0 < sz s i) (hR : ∀ s, AuxNs2818 (R s) (aux_decl_662 en fun i => Fin (sz s i)))
    (π : AuxNs4045 g → Λ) (hm : aux_sym_340 g → Λ) :
    AuxNs2818 (push hm (aux_decl_423 R))
      (aux_decl_662 (E := AuxNs2966 g × E ⊕ aux_sym_340 g)
        (Sum.elim (fun w b => π (auxDef_7949 w.1 (en w.2 b))) fun e b => cond b (hm e) (π (auxDef_172 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  have : ∀ w : AuxNs2966 g × E ⊕ aux_sym_340 g,
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, aux_sym_2965 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  choose a ha hR using fun s => (hR s).aux_lem_10510
  refine AuxNs2818.of_sum_prod_lem_4 (Sum.elim π hm)
    (Sum.elim (fun j _ y => sumProdDef_16 (fun s l t => a s l t ((cardDef_29 sz y).1 s))
      (cardDef_29 sz y).2 j) fun p x y => if (cardDef_29 sz y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · exact aux_eq_lem_5452 (fun s l hl => funext fun t => ha s l t _ _ fun i b hi =>
        hy (.inl (s, i)) b (by simp [hi, hl]))
        fun p hp => congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · simp only [Sum.elim_inr]
      rw [show (cardDef_29 sz y).2 p = (cardDef_29 sz y').2 p from
        congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl)]
  · intro z
    rw [← (cardDef_29 sz).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    rw [show R = fun s x => ∑ y, ∏ l, (a s l (x l) y : ℚ) from funext fun s => funext (hR s),
      push, sum_eq_lem_696]
    refine sum_congr rfl fun aux_sym_7479 _ => ?_
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp [prod_eq_lem_134 (fun s l t => a s l t (aux_sym_7479 s))]
    · intro aux_sym_4502 hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]

end AuxNs1051

end aux_sym_4249
