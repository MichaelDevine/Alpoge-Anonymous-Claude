module

public import Proofs.Finset.FinsetCardSumLe7

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs4452
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → aux_sym_7418}

omit [Val] in
lemma sum_eq_lem_881 (f : (Unit → F) → aux_sym_7418) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma aux_lem_23077 {p : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) : aux_sym_5976 (10 * s + 11) fun x => aux_sym_294 (¬ p x) := by
  have v : aux_sym_9419 fun x : ι ⊕ Unit → F => x (.inr ()) := .aux_sym_353 _
  refine (card_sum_lem_7 (aux_eq_lem_4352 v (aux_lem_2250 (s := 0)) ((aux_sym_5976.val v v v fun _ _ _ => -1).mul (aux_lem_20789 h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_eq_lem_881]
  by_cases q : p x <;> simp [q]

lemma sum_prod_eq_zero_lem_5 [Fintype J] (f : J → aux_sym_7418) :
    ∑ e : J → F, aux_sym_294 (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * aux_sym_294 (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (aux_sym_294 p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (aux_sym_294 (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (aux_eq_lem_2840 rfl))
  · by_contra aux_sym_8036
    have h1 := aux_lem_23864 (left_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_8036))
    obtain ⟨j, hj⟩ := not_forall.1 (aux_lem_23864 (right_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_8036)))
    have hj := (aux_sym_5877 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [aux_eq_lem_2840 q, q, hj]
    · rw [aux_sym_7818 q, h1 (j, k) (Ne.symm q) hj]
  · rw [aux_eq_lem_2840, aux_eq_lem_2840, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((aux_eq_lem_2840 rfl).symm.trans (h j))
    · exact fun q h1 h2 => aux_sym_7818 fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma card_sum_lem_6 [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_5976 s (Φ j)) :
    aux_sym_5976 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, aux_sym_9419 fun x : ι ⊕ J → F => x (.inr j) := fun j => .aux_sym_353 _
  refine (card_sum_lem_7 (((card_lem_107 fun q : J × J => aux_sym_8141 (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (aux_lem_23077 (card_lem_107 fun j => aux_sym_8141 (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (card_prod_lem_3 fun j => aux_lem_18076 _ _ _ _ (v j) (aux_lem_20789 (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sum_prod_eq_zero_lem_5 fun j => Φ j x

def aux_sym_9917 (D i s : ℕ) (Φ : (ι → F) → aux_sym_7418) : Prop :=
  aux_sym_5976 s Φ ∧ ∀ y, AuxNs6840 i (i + 1) (Φ y) ∧ aux_sym_2804 D (Φ y) ≤ 2 ^ (2 * s)

namespace aux_sym_9917
lemma mono (h : aux_sym_9917 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : aux_sym_9917 D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma aux_decl_8 {p : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) : aux_sym_9917 D i s fun x => aux_sym_294 (p x) :=
  ⟨h, fun _ => ⟨(AuxNs5954.aux_sym_294 _).aux_sym_2, (aux_le_lem_3759 _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : aux_sym_9917 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, aux_sym_9419 fun x => g x j) :
    aux_sym_9917 D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : aux_sym_9917 D i s Φ) (h' : aux_sym_9917 D i s' Ψ) : aux_sym_9917 D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, aux_le_lem_1846.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (aux_sym_6881 ..) (by positivity))⟩⟩
omit [Val] in
private lemma sum_le_of_card_lem_10 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → aux_sym_7418} (h : ∀ j, aux_sym_2804 D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : aux_sym_2804 D (∑ j, f j) ≤ 2 ^ s' :=
  calc aux_sym_2804 D (∑ j, f j) ≤ card J * 2 ^ s := (sum_le_of_finset_lem_74 ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma aux_sym_39 [Fintype B] {Φ : (ι ⊕ B → F) → aux_sym_7418} (h : aux_sym_9917 D i s Φ) :
    aux_sym_9917 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.aux_sym_39, fun _ => ⟨AuxNs6840.aux_sym_39 fun _ _ => (h.2 _).1,
    sum_le_of_card_lem_10 (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma aux_decl_306 [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_9917 D i s (Φ j)) :
    aux_sym_9917 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨card_sum_lem_6 fun j => (h j).1, fun _ => ⟨AuxNs6840.aux_sym_39 fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact sum_le_of_card_lem_10 (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end aux_sym_9917

end
end aux_sym_4249.AuxNs385.AuxNs4452
