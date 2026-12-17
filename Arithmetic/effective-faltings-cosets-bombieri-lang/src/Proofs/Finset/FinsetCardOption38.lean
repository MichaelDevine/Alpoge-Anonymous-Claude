module

public import Proofs.Finset.FinsetCardOptionDefs3

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs228
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace aux_sym_1921
variable (C : aux_sym_1921 π)
def aux_sym_8561 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev aux_sym_96 := {p : J × Bool // ¬ C.aux_sym_8154 p.2 p.1}
lemma aux_iff_lem_1839 (p : J × Bool) : C.aux_sym_8561 p = p ↔ C.σ p.2 p.1 = p.1 := by simp [aux_sym_8561, Prod.ext_iff]
lemma aux_eq_lem_13882 (p : J × Bool) : C.aux_sym_8561 (C.aux_sym_8561 p) = p := by simp [aux_sym_8561, C.inv]
lemma aux_sym_71 (p : J × Bool) : C.aux_sym_8561 (C.aux_sym_8561 p) = p ∧ (C.aux_sym_8561 p = p → ¬ C.aux_sym_8154 p.2 p.1) ∧
    (C.aux_sym_8561 p ≠ p → (¬ C.aux_sym_8154 (C.aux_sym_8561 p).2 (C.aux_sym_8561 p).1 ↔ ¬ ¬ C.aux_sym_8154 p.2 p.1)) :=
  ⟨C.aux_eq_lem_13882 p, fun h t => C.aux_ne_lem_83 t ((C.aux_iff_lem_1839 p).1 h), fun h => not_congr (C.aux_iff_lem_1471 (mt (C.aux_iff_lem_1839 p).2 h))⟩
def rep (p : J × Bool) : C.aux_sym_96 :=
  if h : C.aux_sym_8154 p.2 p.1 then ⟨C.aux_sym_8561 p, fun t => (C.aux_iff_lem_1471 (C.aux_ne_lem_83 h)).1 t h⟩ else ⟨p, h⟩
lemma aux_eq_lem_15356 (r : C.aux_sym_96) : C.rep r.1 = r := dif_neg r.2
lemma aux_eq_lem_10100 (p : J × Bool) : C.rep (C.aux_sym_8561 p) = C.rep p := by
  have := C.aux_sym_71 p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma aux_sym_5137 (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.aux_sym_8561 p := by
  unfold rep; split_ifs <;> simp

lemma sum_eq_lem_303 {V : Type} [Fintype V] (G : (J × Bool → V) → aux_sym_7418) :
    ∑ m : J × Bool → V, aux_sym_294 (∀ p, m p = m (C.aux_sym_8561 p)) * G m = ∑ μ : C.aux_sym_96 → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.aux_sym_96 → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.aux_eq_lem_15356] using congrFun e r
  · refine mul_eq_zero_of_left (aux_sym_7818 fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.aux_sym_5137 p with t | t <;> simp only [t, ← e]
  · rw [aux_eq_lem_2840 fun p => by simp only [C.aux_eq_lem_10100], one_mul]
end aux_sym_1921

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (aux_sym_5465 R w ⊕ Bool × L → F) → aux_sym_7418) (c : J → Option (Bool × Fin τ) → F)

def aux_sym_10171 (x : J × Bool × L → F) (y : (J × aux_sym_9112 R) × aux_sym_9070 R τ w → F) : aux_sym_7418 :=
  ∏ j, aux_sym_10849 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def aux_sym_180 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def aux_sym_1921.aux_sym_120 (C : aux_sym_1921 π) (m : J × Bool → aux_sym_5465 R w → F) : (J × aux_sym_9112 R) × aux_sym_9070 R τ w → F :=
  aux_sym_69 e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def aux_sym_1921.aux_sym_283 (C : aux_sym_1921 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : aux_sym_5465 R w → F) : aux_sym_7418 :=
  if C.aux_sym_8561 r = r then aux_sym_294 (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.aux_sym_8561 r) r)))

def auxDef_13779 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma aux_eq_zero_lem_1414 (h2 : auxDef_13779 A) {g g' m x} (h : aux_decl_771 A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [aux_decl_771, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (aux_sym_5877 _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (aux_lem_23864 h).1 (.inr (j, i))]

lemma iff_of_card_lem (hk : card J ≤ 2 ^ k) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (y : (J × aux_sym_9112 R) × aux_sym_9070 R τ w → F)
    (m : J → Bool × aux_sym_5465 R w → F) : (∀ j, optionDef_53 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = aux_sym_69 e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.eq_of_card_lem_5 hk _ _)] using (C.aux_sym_5829 C.a).2 rfl (π⁻¹ j)
  · simp [aux_sym_1921.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem aux_sym_110 (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (x y) :
    aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y = ∑ v, ∑ m : J × Bool → aux_sym_5465 R w → F, aux_sym_294 (∀ p, m p = m (C.aux_sym_8561 p)) *
      (aux_sym_294 (y = C.aux_sym_120 e₁ e₂ e₃ c m) *
        ∏ p, aux_decl_771 A (aux_sym_294 (C.aux_sym_8154 p.2 p.1)) (aux_sym_294 (C.aux_sym_8154 p.2 (C.σ p.2 p.1))) (m p) (aux_sym_180 x v p)) := by
  simp only [aux_sym_10171, aux_sym_10849, ← sum_prod_eq_lem_34, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_eq_lem_59]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, aux_sym_118, prod_mul_distrib, prod_eq_lem_128] at n
    have ok := aux_lem_23864 n.1.1
    obtain rfl : y = aux_sym_69 e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact aux_eq_lem_3202 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sum_eq_lem_593 _).trans (sum_congr rfl fun m _ => ?_)
  simp only [aux_sym_118, prod_mul_distrib, prod_eq_lem_128, Sum.elim_inl, Sum.elim_inr, iff_of_card_lem e₁ e₂ e₃ hk h C, C.aux_sym_7378 hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change aux_sym_7730 y * (aux_sym_294 (y = C.aux_sym_120 e₁ e₂ e₃ c m) * ∏ j, ∏ s, aux_decl_771 A _ _ (m (j, s)) (aux_sym_180 x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := aux_lem_23864 (left_ne_zero_of_mul z)
  refine (eq_of_card_lem_12 e₁ e₂ e₃ hk h C _ fun s y j i t => aux_eq_zero_lem_1414 h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (aux_eq_lem_4920 ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma prod_lem_46 (C : aux_sym_1921 π) (μ : C.aux_sym_96 → aux_sym_5465 R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, aux_decl_771 A (aux_sym_294 (C.aux_sym_8154 p.2 p.1)) (aux_sym_294 (C.aux_sym_8154 p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.aux_sym_96, C.aux_sym_283 A X r (μ r) := by
  rw [prod_pair C.aux_sym_71]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.aux_eq_lem_10100, C.aux_eq_lem_15356, aux_sym_1921.aux_sym_283]
  by_cases n : C.aux_sym_8561 r = r
  · simp [aux_decl_771, n, (C.aux_iff_lem_1839 _).1 n, r.2, funext_iff (α := L)]
  · have := (C.aux_iff_lem_1471 (mt (C.aux_iff_lem_1839 _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [aux_decl_771, aux_sym_1921.aux_sym_8561, r.2, this, mul_comm]

theorem sum_prod_of_card_lem_4 (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π) (x)
    (G : ((J × aux_sym_9112 R) × aux_sym_9070 R τ w → F) → aux_sym_7418) : ∑ y, G y * (aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) =
      ∑ v, ∑ μ : C.aux_sym_96 → aux_sym_5465 R w → F, G (C.aux_sym_120 e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.aux_sym_96, C.aux_sym_283 A (aux_sym_180 x v) r (μ r) := by
  simp only [aux_sym_110 e₁ e₂ e₃ hk h2 h C, C.sum_eq_lem_303, prod_lem_46, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_eq_lem_921]

lemma eq_of_card_lem_24 (hk : card J ≤ 2 ^ k) (h2 : auxDef_13779 A) (h : AuxNs5963 c π) (C : aux_sym_1921 π) {x y}
    (n : aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y ≠ 0) :
    ∃ m : J × Bool → aux_sym_5465 R w → F, (∀ p, m p = m (C.aux_sym_8561 p)) ∧ y = C.aux_sym_120 e₁ e₂ e₃ c m := by
  rw [aux_sym_110 e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, aux_lem_23864 (left_ne_zero_of_mul n), aux_lem_23864 (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma sum_eq_lem_637 (C : aux_sym_1921 π) (x : J × Bool × L → F) :
    (aux_sym_294 (∀ y i, x (y, false, i) = x (π y, true, i)) : aux_sym_7418) =
      ∑ v, aux_sym_294 (∀ p i, aux_sym_180 x v p (false, i) = aux_sym_180 x v (C.aux_sym_8561 p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, aux_sym_180, aux_sym_1921.aux_sym_8561, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_eq_lem_771 (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end aux_sym_4249.AuxNs385.AuxNs228
