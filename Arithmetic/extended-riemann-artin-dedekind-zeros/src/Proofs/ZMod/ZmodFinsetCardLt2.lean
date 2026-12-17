module
public import Proofs.ZMod.ZmodFinsetCardLe13
import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5826
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma aux_lt_lem_1149 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (c : ℕ) :
    aux_sym_5976 (5 * w + 1) fun x => aux_sym_294 (aux_sym_8261 (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact aux_lem_33111 (ZmodFinsetNs5.aux_iff_lem_1013 w ha (fun i => aux_sym_9419.const (aux_sym_7789 w c i)) (aux_sym_9419.const 0) (aux_sym_9419.const 1))
      fun x => by simp [aux_sym_845 hc]
  · exact aux_lem_33111 aux_lem_2250 fun x => aux_eq_lem_2840 (by have := aux_lt_lem_699 (a x); omega)

lemma aux_le_lem_6677 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (c : ℕ) :
    aux_sym_5976 (5 * w + 1) fun x => aux_sym_294 (c ≤ aux_sym_8261 (a x)) := by
  by_cases hc : c < 2 ^ w
  · exact aux_lem_33111 (ZmodFinsetNs5.aux_iff_lem_1013 w ha (fun i => aux_sym_9419.const (aux_sym_7789 w c i)) (aux_sym_9419.const 0) (aux_sym_9419.const 0))
      fun x => by simp [aux_sym_845 hc]
  · exact aux_lem_18852 (aux_lem_33111 (aux_sym_8141 (aux_sym_9419.const 0) (aux_sym_9419.const 0) (aux_sym_9419.const 0) fun _ _ _ => False)
      fun x => aux_eq_lem_4920 (iff_false_intro (by have := aux_lt_lem_699 (a x); omega))) (by omega)

lemma aux_le_lem_9875 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (h off H : ℕ) :
    aux_sym_5976 (10 * w + 2) fun x => aux_sym_294 (off < h + aux_sym_8261 (a x) ∧ h + aux_sym_8261 (a x) ≤ H + off) :=
  aux_lem_18852 (aux_lem_33111 (aux_lem_26413 (aux_le_lem_6677 ha (off + 1 - h)) (aux_lt_lem_1149 ha (H + off + 1 - h)))
    fun x => aux_eq_lem_4920 (by omega)) (by omega)

omit [Val] in
lemma sum_prod_eq_zero_lem_2 (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (aux_sym_294 (aux_sym_294 (k.1 < m) = (0 : F) → z k = 0) : aux_sym_7418) =
    2 ^ min n m := by
  refine (sum_prod_eq_lem_34 (X := fun _ => F)
    fun (k : Fin n) (y : F) => (aux_sym_294 (aux_sym_294 (k.1 < m) = (0 : F) → y = 0) : aux_sym_7418)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (aux_sym_294 (aux_sym_294 (k.1 < m) = (0 : F) → y = 0) : aux_sym_7418) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, aux_sym_294, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma aux_lem_4164 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (n : ℕ) :
    aux_sym_5976 (1003 * (n + w + 1)) fun x => 2 ^ min n (aux_sym_8261 (a x)) := by
  have h1 : aux_sym_5976 (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      aux_sym_294 (∀ j, y (.inr (.inl j)) = aux_sym_294 (j.1 < aux_sym_8261 fun i => a (fun k => y (.inl k)) i)) :=
    aux_lt_lem_559 (fun i => (ha i).aux_sym_9758 Sum.inl) fun j => aux_sym_9419.aux_sym_353 _
  have h2 : aux_sym_5976 (Fintype.card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      aux_sym_294 (∀ k, y (.inr (.inl k)) = 0 → y (.inr (.inr k)) = 0) :=
    card_lem_107 fun k => aux_sym_8141 (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.const 0) fun p q _ => p = 0 → q = 0
  refine aux_lem_18852 (aux_lem_33111 (card_sum_lem_7 (aux_lem_26413 h1 h2)) fun x => ?_) (by simp; omega)
  have e (o : Fin n → F) : (aux_sym_294 (∀ j, o j = aux_sym_294 (j.1 < aux_sym_8261 (a x))) : aux_sym_7418) =
      aux_sym_294 (o = fun j => aux_sym_294 (j.1 < aux_sym_8261 (a x))) := aux_eq_lem_4920 funext_iff.symm
  rw [sum_eq_lem_922, ← sum_prod_eq_zero_lem_2 (aux_sym_8261 (a x))]
  simp only [Sum.elim_inl, Sum.elim_inr, ← aux_eq_lem_2442, ← mul_sum]
  eta_reduce
  simp only [e, sum_eq_lem_921, prod_eq_lem_128]

omit [Val] in
lemma aux_eq_lem_5383 (z : Fin (T + w) → F) : aux_sym_8261 (fun k => z (Fin.natAdd T k)) = aux_sym_8261 z / 2 ^ T := by
  have hl := aux_lt_lem_699 fun i : Fin T => z (Fin.castAdd w i)
  rw [aux_sym_4844] at hl
  rw [aux_sym_4844 z, Fin.sum_univ_add, aux_sym_4844]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

private lemma aux_lem_18382 {s s' : ℕ} {Φ Ψ : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (h' : aux_sym_5976 s' Ψ) :
    aux_sym_5976 (s + s') fun x => Φ x * Ψ x :=
  aux_sym_5976.mono (aux_sym_5976.aux_sym_5300 (J := Bool) (s := fun t => if t then s else s')
    (Φ := fun t => if t then Φ else Ψ) fun t => by cases t <;> assumption) (by simp) fun x => by simp

lemma aux_le_lem_4569 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (hd : ∀ i, aux_sym_9419 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → aux_sym_7418, aux_sym_5976 (1100 * (n + T + w + 1)) f ∧
      ∀ x, aux_sym_8261 (a x) ≤ off → f x = 2 ^ min n ((off - aux_sym_8261 (a x) + aux_sym_8261 (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (true, i))
  let a' (y : ι ⊕ Bool × Fin (T + w) → F) := a fun j => y (.inl j)
  let aux_sym_7403 (y : ι ⊕ Bool × Fin (T + w) → F) := ad fun j => y (.inl j)
  have hA := aux_eq_lem_3576 (T + w) (a := fun _ => aux_sym_7789 (T + w) off) (b := fun y => aux_sym_287 (T + w) (aux_sym_7403 y))
    (c := c) (fun _ => aux_sym_9419.const _) (aux_lem_3365 fun i => (hd i).aux_sym_9758 Sum.inl) (fun _ => aux_sym_9419.aux_sym_353 _) (aux_sym_9419.const 0)
  have hB := aux_eq_lem_3576 (T + w) (a := q) (b := fun y => aux_sym_287 (T + w) (a' y)) (c := c)
    (fun _ => aux_sym_9419.aux_sym_353 _) (aux_lem_3365 fun i => (ha i).aux_sym_9758 Sum.inl) (fun _ => aux_sym_9419.aux_sym_353 _) (aux_sym_9419.const 0)
  have hP := aux_lem_4164 (a := fun y k => q y (Fin.natAdd T k)) (fun _ => aux_sym_9419.aux_sym_353 _) n
  refine ⟨_, aux_lem_18852 (card_sum_lem_7 (aux_lem_18382 (aux_lem_26413 hA hB) hP)) (by simp; omega), fun x hx => ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + aux_sym_8261 (ad x) < 2 ^ (T + w) := by have := aux_lt_lem_699 (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p => aux_sym_7789 (T + w) (if p.1 then off + aux_sym_8261 (ad x) - aux_sym_8261 (a x) else off + aux_sym_8261 (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (aux_sym_8261 (fun i => b (false, i)) = off + aux_sym_8261 (ad x) ∧
      aux_sym_8261 (fun i => b (false, i)) = aux_sym_8261 (fun i => b (true, i)) + aux_sym_8261 (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ⟨congrFun (aux_sym_4108 h1), congrFun (aux_sym_4108 (by omega))⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [funext h1, funext h2, aux_sym_845 hX, aux_sym_845 (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := hoff.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  simp only [Sum.elim_inl, Sum.elim_inr, c, q, a', aux_sym_7403, aux_eq_lem_14809 (Nat.le_add_left _ _),
    aux_eq_lem_14809 (Nat.le_add_right _ _), aux_sym_845 ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, sum_eq_lem_921, b₀, ↓reduceIte]
  rw [aux_eq_lem_5383, aux_sym_845 (by omega)]
  congr 3
  omega

omit [Val] in
lemma sum_eq_lem_627 {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  exact_mod_cast Int.sum_range_add_ediv (q : ℤ) hN

omit [Val] in
lemma sum_eq_lem_825 {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : zmodDef T, min n ((q + aux_sym_8261 g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : zmodDef T) : min n ((q + aux_sym_8261 g) / 2 ^ T) = (q + aux_sym_8261 g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := aux_lt_lem_699 g; nlinarith)))
  simp_rw [this]
  conv_rhs => rw [← sum_eq_lem_627 h2 q, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ => rfl

lemma aux_le_lem_1504 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (hd : ∀ i, aux_sym_9419 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418, AuxNs5964 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, aux_sym_8261 (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, hfx⟩ := aux_le_lem_4569 ha hd n hoff
  refine ⟨_, aux_sym_8938.loc (T := T) hf, fun x S hx hS hSo h_step_32020 => ?_⟩
  simp only [fun g => hfx (x g) ((hS g).trans_le hSo), hS, hx, prod_pow_eq_pow_sum]
  rw [sum_eq_lem_825 (by omega)]

end
end aux_sym_4249.AuxNs385.AuxNs5826
