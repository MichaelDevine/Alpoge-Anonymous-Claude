module

public import Proofs.Topology.ZmodFilterLog5

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace AuxNs32

lemma aux_eq_lem_13102 {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, aux_sym_9419 (a · i)) (hb : ∀ i, aux_sym_9419 (b · i)) : aux_sym_5976 (m + n) fun x => aux_sym_294 (aux_sym_8261 (a x) = aux_sym_8261 (b x)) := by
  refine (card_eq_lem_35 (aux_lem_3365 (w := m + n) ha) (aux_lem_3365 (w := m + n) hb)).mono (by simp) fun x => aux_eq_lem_4920 ?_
  rw [← aux_injective_lem_145.eq_iff, aux_eq_lem_14809 (Nat.le_add_right m n), aux_eq_lem_14809 (Nat.le_add_left n m)]

omit V in
lemma sum_lt_of_finset_lem_5 {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, aux_sym_8261 (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, aux_sym_8261 (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (aux_lt_lem_699 _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma finset_sum_le_lem_82 {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma aux_le_lem_57 {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, aux_sym_9419 (a · j i)) → (∀ i, aux_sym_9419 (o · i)) →
      aux_sym_5976 s fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j ∈ S, aux_sym_8261 (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (aux_eq_lem_13102 (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [aux_sym_4844]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (aux_eq_lem_13102 ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := finset_sum_le_lem_82 (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (card_lem_81 (w := v + n) (v := fun x b => ∑ j ∈ H b, aux_sym_8261 (a x j))
      (p := fun x c => aux_sym_8261 (o x) = c true + c false) (fun x b => sum_lt_of_finset_lem_5 (hH b) _)
      (card_lem_107 fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).aux_sym_9758 Sum.inl) fun i => aux_sym_9419.aux_sym_353 _)
      (aux_lem_33111 (aux_eq_lem_3576 (v + (n + 1)) (a := fun x => aux_sym_287 _ fun i => x (.inr (true, i)))
        (b := fun x => aux_sym_287 _ fun i => x (.inr (false, i))) (aux_lem_3365 fun _ => aux_sym_9419.aux_sym_353 _) (aux_lem_3365 fun _ => aux_sym_9419.aux_sym_353 _)
        (fun i => (ho i).aux_sym_9758 Sum.inl) (aux_sym_9419.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [aux_eq_lem_14809 hw, ZMod.val_zero, add_zero]

omit V in
lemma aux_le_lem_5118 (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma card_sum_eq_lem_28 {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, aux_sym_9419 (a · j i))
    (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (45 * (card J * (v + 1)) + w) fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j, aux_sym_8261 (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (aux_eq_lem_13102 (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [aux_sym_4844]
  obtain ⟨n, h1, h2⟩ := aux_le_lem_5118 (card J)
  obtain ⟨s, hs, ht⟩ := aux_le_lem_57 (J := J) (v := v) n
  refine (card_lem_81 (G := Unit) (w := v + n) (v := fun x _ => ∑ j, aux_sym_8261 (a x j))
    (p := fun x c => aux_sym_8261 (o x) = c ()) (fun x _ => sum_lt_of_finset_lem_5 h1 _)
    (card_lem_107 fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).aux_sym_9758 Sum.inl) fun i => aux_sym_9419.aux_sym_353 _)
    (aux_eq_lem_13102 (fun i => (ho i).aux_sym_9758 Sum.inl) fun i => aux_sym_9419.aux_sym_353 (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma sum_eq_lem_243 (a : J → F) : wt a = ∑ j, aux_sym_8261 fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases aux_sym_5877 (a j) with e | e <;> simp [e, aux_sym_4844, ZMod.val_one]

omit V [Nonempty ι] in
lemma aux_sym_6537 (a : J → F) : wt a ≤ card J := card_le_univ _

lemma aux_decl_297 {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, aux_sym_9419 (a · j))
    (ho : ∀ i, aux_sym_9419 (o · i)) : aux_sym_5976 (90 * card J + w) fun x => aux_sym_294 (aux_sym_8261 (o x) = wt (a x)) :=
  (card_sum_eq_lem_28 (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [sum_eq_lem_243]

def aux_sym_8356 {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma aux_iff_lem_884 {n N : ℕ} (o : Fin n → F) : (∀ j, o j = aux_sym_294 (j.1 < N)) ↔
    (∀ j, o j = 1 → o (aux_sym_8356 j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [aux_iff_lem_858]
  have key : (∀ j, o j = 1 → o (aux_sym_8356 j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (aux_sym_6537 o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (aux_sym_8356 j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma aux_sym_3432 {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (ho : ∀ i, aux_sym_9419 (o · i)) : aux_sym_5976 (200 * (n + w + 1)) fun x => aux_sym_294 (∀ j, o x j = aux_sym_294 (j.1 < aux_sym_8261 (a x))) := by
  have c : ∀ t, aux_sym_9419 fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have ho' := fun j => (ho j).aux_sym_9758 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := aux_lem_3365 (w := n + w) fun j => (ha j).aux_sym_9758 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413 (aux_decl_297 ho' fun i => c (some i))
    (ZmodFinsetNs5.aux_iff_lem_1013 (n + w) (fun i => c (some i)) ha' (aux_sym_9419.const 0) (c none)))
    (aux_lem_26413 (card_lem_107 fun j => aux_sym_8141 (ho' j) (ho' (aux_sym_8356 j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (aux_lem_26413 (ZmodFinsetNs5.aux_iff_lem_1013 (n + w) (fun i => c (some i)) ha' (aux_sym_9419.const 1) (aux_sym_9419.const 1))
      (card_lem_107 fun j => aux_sym_8141 (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (aux_sym_294 (wt (o x) < aux_sym_8261 (a x))) (aux_sym_7789 (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((aux_sym_6537 _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, aux_eq_lem_14809 (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, aux_iff_lem_884]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [aux_iff_lem_858.2 (h.1 ▸ h.2), congrFun (aux_sym_4108 h.1) i]
  · rintro rfl
    simp only [Option.elim, aux_sym_845 hlt, aux_sym_9302, and_self]
  · rintro rfl
    simp only [Option.elim, aux_sym_845 hlt, aux_sym_9302, imp_forall_iff]

end AuxNs32
end
end aux_sym_4249.AuxNs385
