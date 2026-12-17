module

public import Proofs.Finset.FinsetCardSumLe7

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
  · refine aux_lem_33111 (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w ha (fun i => aux_sym_9419.const (aux_sym_7789 w c i)) (aux_sym_9419.const 0) (aux_sym_9419.const 1)) fun x => ?_
    simp [aux_sym_845 hc]
  · exact aux_lem_33111 aux_lem_2250 fun x => aux_eq_lem_2840 ((aux_lt_lem_699 _).trans_le (not_lt.1 hc))

lemma aux_le_lem_6677 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (c : ℕ) :
    aux_sym_5976 (5 * w + 1) fun x => aux_sym_294 (c ≤ aux_sym_8261 (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine aux_lem_33111 (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w ha (fun i => aux_sym_9419.const (aux_sym_7789 w c i)) (aux_sym_9419.const 0) (aux_sym_9419.const 0)) fun x => ?_
    simp [aux_sym_845 hc]
  · refine aux_lem_33111 (aux_lem_18852 (aux_sym_8141 (aux_sym_9419.const 0) (aux_sym_9419.const 0) (aux_sym_9419.const 0) fun _ _ _ => False) (by omega))
      fun x => aux_eq_lem_4920 (iff_false_intro fun h => hc (h.trans_lt (aux_lt_lem_699 _)))

lemma aux_le_lem_9875 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (h off H : ℕ) :
    aux_sym_5976 (10 * w + 2) fun x => aux_sym_294 (off < h + aux_sym_8261 (a x) ∧ h + aux_sym_8261 (a x) ≤ H + off) :=
  (aux_lem_26413 (aux_le_lem_6677 ha (off + 1 - h)) (aux_lt_lem_1149 ha (H + off + 1 - h))).mono (by omega)
    fun x => aux_eq_lem_4920 (by omega)

omit [Val] in
lemma sum_prod_eq_zero_lem_2 (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (aux_sym_294 (aux_sym_294 (k.1 < m) = (0 : F) → z k = 0) : aux_sym_7418) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (aux_sym_294 (aux_sym_294 (k < m) = (0 : F) → y = 0) : aux_sym_7418) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_prod_eq_lem_34 fun (k : Fin n) (y : F) => (aux_sym_294 (aux_sym_294 (k.1 < m) = (0 : F) → y = 0) : aux_sym_7418)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : aux_sym_7418) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma aux_lem_4164 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (n : ℕ) :
    aux_sym_5976 (1003 * (n + w + 1)) fun x => 2 ^ min n (aux_sym_8261 (a x)) := by
  have aux_sym_3432 := aux_lt_lem_559 (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).aux_sym_9758 Sum.inl)
    fun _ => aux_sym_9419.aux_sym_353 _
  have free := card_sum_lem_7 (ι := ι ⊕ Fin n) (B := Fin n) (card_prod_lem_3 fun k : Fin n =>
    aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inl (.inr k))) (aux_sym_9419.aux_sym_353 (.inr k)) (aux_sym_9419.aux_sym_353 (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (card_sum_lem_7 (aux_sym_3432.mul free)).mono (by simp; omega) fun x => ?_
  rw [← sum_prod_eq_zero_lem_2, ← sum_eq_lem_921 (fun k : Fin n => (aux_sym_294 (k.1 < aux_sym_8261 (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (aux_sym_294 (o k = 0 → z k = 0) : aux_sym_7418)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (aux_eq_lem_4920 funext_iff.symm)

omit [Val] in
lemma aux_eq_lem_5383 (z : Fin (T + w) → F) : aux_sym_8261 (fun k => z (Fin.natAdd T k)) = aux_sym_8261 z / 2 ^ T := by
  have e : aux_sym_8261 z = aux_sym_8261 (fun k => z (Fin.castAdd w k)) + 2 ^ T * aux_sym_8261 fun k => z (Fin.natAdd T k) := by
    simp only [aux_sym_4844, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (aux_lt_lem_699 _), zero_add]

lemma aux_le_lem_4569 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (hd : ∀ i, aux_sym_9419 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → aux_sym_7418, aux_sym_5976 (1100 * (n + T + w + 1)) f ∧
      ∀ x, aux_sym_8261 (a x) ≤ off → f x = 2 ^ min n ((off - aux_sym_8261 (a x) + aux_sym_8261 (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ B → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have aux_sym_5847 := aux_eq_lem_3576 (T + w) (ι := ι ⊕ B) (a := fun _ => aux_sym_7789 (T + w) off)
    (b := fun x => aux_sym_287 (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => aux_sym_9419.const _) (aux_lem_3365 fun i => (hd i).aux_sym_9758 Sum.inl) (fun _ => v _) (aux_sym_9419.const 0)
  have aux_sym_10139 := aux_eq_lem_3576 (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => aux_sym_287 (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (aux_lem_3365 fun i => (ha i).aux_sym_9758 Sum.inl) (fun _ => v _) (aux_sym_9419.const 0)
  have pow := aux_lem_4164 (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, aux_lem_18852 (card_sum_lem_7 ((aux_lem_26413 aux_sym_5847 aux_sym_10139).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have aux_sym_7269 : off + aux_sym_8261 (ad x) < 2 ^ (T + w) := by
    have := aux_lt_lem_699 (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => aux_sym_7789 (T + w) (cond t.1 (off - aux_sym_8261 (a x) + aux_sym_8261 (ad x)) (off + aux_sym_8261 (ad x))) t.2
  have h0 : aux_sym_8261 (fun k => b₀ (false, k)) = off + aux_sym_8261 (ad x) := aux_sym_845 aux_sym_7269
  have h1 : aux_sym_8261 (fun k => b₀ (true, k)) = off - aux_sym_8261 (a x) + aux_sym_8261 (ad x) :=
    aux_sym_845 (k := off - aux_sym_8261 (a x) + aux_sym_8261 (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, aux_eq_lem_14809 (Nat.le_add_right T w), aux_eq_lem_14809 (Nat.le_add_left w T),
    aux_sym_845 (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← aux_eq_lem_5383, ← sum_eq_lem_921 b₀ fun b => (2 : aux_sym_7418) ^ min n (aux_sym_8261 fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (aux_eq_lem_4920 ?_)
  change aux_sym_8261 (fun k => b (false, k)) = off + aux_sym_8261 (ad x) ∧
    aux_sym_8261 (fun k => b (false, k)) = aux_sym_8261 (fun k => b (true, k)) + aux_sym_8261 (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (aux_sym_4108 h.1) k
    · exact congrFun (aux_sym_4108 (show aux_sym_8261 (fun k => b (true, k)) = off - aux_sym_8261 (a x) + aux_sym_8261 (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma sum_eq_lem_627 {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma sum_eq_lem_825 {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : zmodDef T, min n ((q + aux_sym_8261 g) / 2 ^ T) = q := by
  have h : ∀ g : zmodDef T, min n ((q + aux_sym_8261 g) / 2 ^ T) = (q + aux_sym_8261 g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := aux_lt_lem_699 g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (sum_eq_lem_627 (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma aux_le_lem_1504 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (hd : ∀ i, aux_sym_9419 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418, AuxNs5964 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, aux_sym_8261 (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := aux_le_lem_4569 ha hd n hoff
  refine ⟨_, aux_sym_267.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [sum_eq_lem_825 (by omega)]

end
end aux_sym_4249.AuxNs385.AuxNs5826
