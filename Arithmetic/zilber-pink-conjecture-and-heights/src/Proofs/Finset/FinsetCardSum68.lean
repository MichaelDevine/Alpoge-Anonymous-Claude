module

public import Proofs.Finset.FinsetCardOption58
public import Proofs.Finset.FinsetCardSum61
import Proofs.ZMod.ZmodExpFinsetDefs

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : AuxNs841} {J AuxStruct224 : Type} [Fintype J] [Fintype AuxStruct224] (A : AuxNs4452 x w)

def sumProdDef_14 (D i : ℕ) (p : AuxNs841) : Prop := ∀ (y : Bool → aux_sym_5109 x w → F) t,
  AuxNs2322 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, aux_sym_294 (aux_sym_10362 a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev aux_sym_140 (b : Bool) : aux_sym_604 x w ⊕ AuxStruct242 x w := .inl (.inl (.inl (.inl b)))
def aux_sym_5369 (c : J → Bool ⊕ AuxStruct224 → F) (y : J → aux_sym_5109 x w → F) (t : J → Bool × aux_sym_5109 x w → F)
    (v : J → aux_sym_604 x w ⊕ AuxStruct242 x w → F) : aux_sym_7418 :=
  aux_sym_294 (aux_sym_1152 c) * (aux_sym_294 (∀ j, v j = v (aux_sym_8561 c j)) *
    ∏ j, aux_decl_26 A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_eq_lem_34 {R : Type} {a : Bool ⊕ R → F} (h : aux_sym_6589 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : optionDef_97, aux_sym_294 ((fun c => if st = some c then 1 else 0) = k) * aux_sym_294 (aux_sym_10362 a st) =
      (aux_sym_294 ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : aux_sym_7418) := by
  obtain ⟨s, hs⟩ := AuxNs228.aux_iff_lem_385 (a := Sum.elim (fun c => a (.inl c)) Empty.elim) h
  have hs' : ∀ st, aux_sym_10362 a st ↔ st = s := hs
  simp only [hs', mul_comm _ (aux_sym_294 (_ = s)), sum_eq_lem_921, (hs' s).2 rfl _, aux_sym_9302]

lemma aux_lem_5034 (h0 : AuxNs5469 A) (h1 : AuxNs2836 A) (h2 : sumProdDef_14 A D i p) (y y' : aux_sym_5109 x w → F)
    (t t' : Bool × aux_sym_5109 x w → F) :
    AuxNs408 D i p 1 0 (fun _ : Unit => aux_sym_294 (y = y') * aux_sym_7938 t * aux_sym_7938 t')
      (fun _ (v : aux_sym_604 x w ⊕ AuxStruct242 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) *
          aux_sym_7938 t'))
      fun _ v c => if v (aux_sym_140 c) = 1 then 1 else 0 := by
  refine (aux_lem_274 (m' := 0) (AuxNs408.aux_sym_62 fun _ => h2 (fun b => cond b y' y) t) (fun _ => aux_sym_7938 t')
    (fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2) fun _ => (aux_le_lem_3759 _).trans (by simp)).congr
    (fun _ => by simp only [← aux_eq_lem_2442, cond_false, cond_true, aux_sym_7938]; ring) fun _ k => ?_
  conv_lhs => rw [aux_sym_10983, aux_sym_10983, aux_sym_10983]
  simp only [aux_sym_140, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond_true, cond_false,
    sum_comm (s := (univ : Finset optionDef_97))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  rw [h0 _ _ t' t]
  by_cases ha : aux_sym_6589 a ≤ 1
  · erw [← sum_eq_lem_34 ha k, sum_mul]
    exact sum_congr rfl fun st _ => by ring
  · rw [not_not.1 (mt (fun h => (h1 false a m θ y σ t h).2.2.2.1) ha)]
    simp

lemma aux_eq_zero_lem_1795 (t : Bool × aux_sym_5109 x w → F) : AuxNs408 D i p 1 0 (fun _ : Unit => aux_sym_7938 t)
    (fun _ (v : aux_sym_604 x w ⊕ AuxStruct242 x w → F) =>
      aux_sym_294 ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * aux_sym_7938 t)
    fun _ v c => if v (aux_sym_140 c) = 1 then 1 else 0 := by
  have z (v : aux_sym_604 x w ⊕ AuxStruct242 x w → F) :
      ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, Sum.forall (α := aux_sym_604 x w) (β := AuxStruct242 x w)]
  refine ((AuxNs408.const (f := fun _ : Unit => aux_sym_7938 t) (m := 0) (fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2)
    fun _ => (aux_le_lem_3759 _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ => rfl)
    fun _ k => ?_
  simp only [aux_eq_lem_4920 (z _), mul_left_comm _ (aux_sym_294 (_ = (0 : aux_sym_604 x w ⊕ AuxStruct242 x w → F))), sum_eq_lem_921]
  simp [aux_sym_140]

lemma aux_lem_7422 (h0 : AuxNs5469 A) (h1 : AuxNs2836 A) (h2 : sumProdDef_14 A D i p) (c : J → Bool ⊕ AuxStruct224 → F)
    (y : J → aux_sym_5109 x w → F) (t : J → Bool × aux_sym_5109 x w → F) :
    AuxNs408 D i p (card J) 0
      (fun _ : Unit => aux_sym_294 (aux_sym_1152 c ∧ ∀ i j, auxDef_73 c i j → ∀ k, y i k = y j k) * ∏ j, aux_sym_7938 (t j))
      (fun _ => aux_sym_5369 A c y t) fun _ v b => wt fun j => v j (aux_sym_140 b) * c j (.inl false) := by
  by_cases hV : aux_sym_1152 c
  swap
  · exact aux_lem_527 (fun _ => by simp [hV]) fun _ _ => by simp [aux_sym_5369, hV]
  have hπ := aux_lem_11034 c hV
  have pair (j : {j // aux_sym_96 c j}) : AuxNs408 D i p 1 0
      (fun _ : Unit => if aux_sym_8561 c j = j then aux_sym_7938 (t j) else
        aux_sym_294 (y j = y (aux_sym_8561 c j)) * aux_sym_7938 (t j) * aux_sym_7938 (t (aux_sym_8561 c j)))
      (fun _ (v : aux_sym_604 x w ⊕ AuxStruct242 x w → F) =>
        aux_decl_26 A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j) *
          if aux_sym_8561 c j = j then 1 else aux_decl_26 A (c (aux_sym_8561 c j)) (fun k => v (.inl k))
            (fun k => v (.inr k)) (y (aux_sym_8561 c j)) (t (aux_sym_8561 c j)))
      fun _ v b => if v (aux_sym_140 b) = 1 then 1 else 0 := by
    by_cases n : aux_sym_8561 c j = j
    · exact (aux_eq_zero_lem_1795 (t j)).congr (fun _ => if_pos n) fun _ k => sum_congr rfl fun v _ => by
        simp [aux_decl_26, n, aux_ne_lem_105 hπ n]
    · obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_ne_lem_133 hπ n j.2
      exact (aux_lem_5034 h0 h1 h2 (y j) (y (aux_sym_8561 c j)) (t j) (t (aux_sym_8561 c j))).congr (fun _ => if_neg n)
        fun _ k => sum_congr rfl fun v _ => by simp [aux_decl_26, n, a1, a2, a3, aux_sym_6438]
  refine aux_lem_22596 (n := fun _ v b => ∑ j : {j // aux_sym_96 c j}, if v j (aux_sym_140 b) = 1 then 1 else 0)
    (((AuxNs408.aux_decl_100 pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
      (fun _ => ?_) fun _ k => ?_) ?_
  · rw [aux_eq_lem_4920 (and_iff_right hV), aux_eq_lem_4920 (aux_iff_lem_1375 hπ y), ← prod_eq_lem_128, ← prod_mul_distrib,
      prod_pair (aux_iff_lem_1931 hπ)]
    refine prod_congr rfl fun j _ => ?_
    by_cases n : aux_sym_8561 c j = j
    · simp [n, aux_ne_lem_105 hπ n]
    · obtain ⟨a1, -, a3, -⟩ := aux_ne_lem_133 hπ n j.2
      have e k : y (aux_sym_8561 c j) k = y j k ↔ y j k = y (aux_sym_8561 c j) k := eq_comm
      simp only [if_neg n, (hπ j.1).1, a1, a3, eq_self_iff_true, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, aux_eq_lem_2442, and_self, mul_assoc]
  · simp only [aux_sym_5369, aux_eq_lem_2840 hV, one_mul]
    exact sum_prod_eq_lem_11 (aux_iff_lem_1931 hπ) (fun (u : _ → _ → F) =>
        aux_sym_294 ((fun b => ∑ j, if u j (aux_sym_140 b) = 1 then 1 else 0) = k))
      fun j v => aux_decl_26 A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  · intro _ v hF
    ext b
    unfold aux_sym_5369 at hF
    rw [sum_eq_lem_243, ← sum_subtype (univ.filter (aux_sym_96 c)) (by simp)
      fun j => if v j (aux_sym_140 b) = 1 then 1 else 0, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have mk := (aux_decl_429 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul hF)) j
      (mem_univ _))).1
    rcases aux_sym_5877 (v j (aux_sym_140 b)) with e | e
    · simp [e]
    · have act : c j (.inl true) = 1 := not_not.1 fun o =>
        one_ne_zero (e.symm.trans (congrFun (mk.1 o) (.inl (.inl b))))
      rcases aux_sym_5877 (c j (.inl false)) with r | r <;> simp [e, r, aux_sym_96, act]

end
end aux_sym_4249.AuxNs385.AuxNs5553
