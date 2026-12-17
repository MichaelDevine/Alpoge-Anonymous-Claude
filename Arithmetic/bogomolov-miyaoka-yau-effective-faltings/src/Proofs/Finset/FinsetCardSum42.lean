module

public import Proofs.Topology.ZmodFilterLog

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_4546
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

def aux_sym_7575 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def AuxNs2220 (a κ n : ℕ) : Prop := aux_sym_7575 a κ ≤ n ∧ n < aux_sym_7575 a (κ + 1)

variable {a j k n κ w : ℕ}

lemma AuxNs2220.le (h : AuxNs2220 a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma aux_exists_lem_180 (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), AuxNs2220 a κ n := by
  have ex : ∃ κ, n < aux_sym_7575 a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show aux_sym_7575 a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma aux_lem_24401 (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : aux_sym_7575 a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma sum_eq_lem_243 (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma aux_sym_1738 {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (aux_sym_294 (AuxNs2220 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (aux_sym_294 (AuxNs2220 a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (aux_sym_294 (AuxNs2220 a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [sum_eq_lem_243 S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (aux_sym_9302.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma card_lt_lem_22 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, aux_sym_9419 (act · i)) (ho : aux_sym_9419 o)
    (aux_sym_5952 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    aux_sym_5976 (20 * (card J + 1) * (w + 1)) fun x => aux_sym_294 (o x = aux_sym_294 (wt (act x) < n)) := by
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have hc : ∀ (p : J → Prop) t, aux_sym_8261 (aux_sym_7789 (w + 1) (aux_sym_1771 p t)) = aux_sym_1771 p t := fun p t =>
    aux_sym_845 ((card_le_univ _).trans_lt aux_sym_5952)
  have hw : ∀ x, wt (act x) = aux_sym_1771 (act x · = 1) (card J) := fun x => by rw [card_eq_lem_85, wt]; congr
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_eq_lem_134 (fun j => (ha j).aux_sym_9758 Sum.inl) fun t k => v (t, k))
    (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 (w + 1) (fun k => v (.last _, k)) (fun k => aux_sym_9419.const (aux_sym_7789 (w + 1) n k))
      (aux_sym_9419.const 0) (ho.aux_sym_9758 Sum.inl))) (fun x p => aux_sym_7789 (w + 1) (aux_sym_1771 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, aux_sym_845 hn, aux_iff_lem_858, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (aux_injective_lem_145 ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma card_eq_lem_118 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, aux_sym_9419 (act · i)) (ho : aux_sym_9419 o)
    (aux_sym_5952 : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    aux_sym_5976 (50 * (card J + 1) * (j + k + 2)) fun x => aux_sym_294 (o x = aux_sym_294 (AuxNs2220 a κ (wt (act x)))) := by
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le aux_sym_5952) (aux_lem_24401 (κ := j + 1) le_rfl hk)
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413
    (card_lt_lem_22 (fun i => (ha i).aux_sym_9758 Sum.inl) (v false) hJ' (aux_lem_24401 (κ := κ) (by omega) hk))
    (card_lt_lem_22 (fun i => (ha i).aux_sym_9758 Sum.inl) (v true) hJ' (aux_lem_24401 (κ := κ + 1) (by omega) hk)))
    (aux_sym_8141 (ho.aux_sym_9758 Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => aux_sym_294 (wt (act x) < aux_sym_7575 a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, aux_iff_lem_858, ne_eq, aux_sym_9302, aux_sym_9302, not_lt, AuxNs2220]

end

end
end aux_sym_4249.AuxNs385.aux_sym_4546
