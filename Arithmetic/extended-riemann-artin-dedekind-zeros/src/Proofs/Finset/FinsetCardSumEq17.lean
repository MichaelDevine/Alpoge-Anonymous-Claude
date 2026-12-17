module
public import Proofs.ZMod.ZmodFinsetCardLe13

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
  have h1 : aux_sym_5976 (1 + s) fun y : ι ⊕ Unit → F => (-1 : aux_sym_7418) * aux_sym_294 (p fun i => y (Sum.inl i)) :=
    (aux_sym_5976.val (aux_sym_9419.aux_sym_353 (Sum.inr ())) (aux_sym_9419.aux_sym_353 (Sum.inr ())) (aux_sym_9419.aux_sym_353 (Sum.inr ())) fun _ _ _ => -1).mul (aux_lem_20789 h Sum.inl)
  refine aux_sym_5976.mono (card_sum_lem_7 (B := Unit) (aux_eq_lem_4352 (aux_sym_9419.aux_sym_353 (Sum.inr ())) (aux_lem_2250 (s := 0)) h1)) (by simp; omega) fun x => ?_
  rw [sum_eq_lem_881]
  by_cases hp : p x <;> simp [aux_sym_294, hp]

lemma sum_prod_eq_zero_lem_5 [Fintype J] (f : J → aux_sym_7418) :
    ∑ e : J → F, aux_sym_294 (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * aux_sym_294 (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  refine (Fintype.sum_of_injective (fun j k => (aux_sym_294 (k = j) : F)) (fun j j' e => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · simpa [aux_sym_294] using congrFun e j
  · by_contra h0
    obtain ⟨h1, h2⟩ : (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) ∧ ¬ ∀ j, e j = 0 :=
      aux_lem_23864 (K := aux_sym_7418) (by rw [aux_eq_lem_15625]; exact left_ne_zero_of_mul h0)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    have hj1 : e j = 1 := (aux_sym_5877 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    by_cases hk : k = j
    · simp [aux_sym_294, hk, hj1]
    · simp [aux_sym_294, hk, h1 (j, k) (Ne.symm hk) hj1]
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [aux_sym_294, hk]) (by simp)]
    simp [aux_sym_294]

lemma card_sum_lem_6 [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_5976 s (Φ j)) :
    aux_sym_5976 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have hp : aux_sym_5976 (Fintype.card (J × J) * 1) fun y : ι ⊕ J → F =>
      aux_sym_294 (∀ q : J × J, q.1 ≠ q.2 → y (Sum.inr q.1) = 1 → y (Sum.inr q.2) = 0) :=
    card_lem_107 fun q => aux_sym_8141 (aux_sym_9419.aux_sym_353 (Sum.inr q.1)) (aux_sym_9419.aux_sym_353 (Sum.inr q.2)) (aux_sym_9419.aux_sym_353 (Sum.inr q.2))
      fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0
  have hz : aux_sym_5976 (10 * (Fintype.card J * 1) + 11) fun y : ι ⊕ J → F => aux_sym_294 (¬ ∀ j, y (Sum.inr j) = 0) :=
    aux_lem_23077 (card_lem_107 fun j => aux_sym_8141 (aux_sym_9419.aux_sym_353 (Sum.inr j)) (aux_sym_9419.aux_sym_353 (Sum.inr j)) (aux_sym_9419.aux_sym_353 (Sum.inr j)) fun a _ _ => a = 0)
  have hq : aux_sym_5976 (Fintype.card J * (10 * s)) fun y : ι ⊕ J → F =>
      ∏ j, if y (Sum.inr j) = 1 then Φ j (fun i => y (Sum.inl i)) else 1 :=
    card_prod_lem_3 fun j => aux_lem_18076 _ _ _ _ (aux_sym_9419.aux_sym_353 (Sum.inr j)) (aux_lem_20789 (h j) Sum.inl)
  refine aux_sym_5976.mono (card_sum_lem_7 (B := J) ((hp.mul hz).mul hq)) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod]; ring
  · exact sum_prod_eq_zero_lem_5 (J := J) fun j => Φ j x

def aux_sym_9917 (D i s : ℕ) (Φ : (ι → F) → aux_sym_7418) : Prop :=
  aux_sym_5976 s Φ ∧ ∀ y, AuxNs6840 i (i + 1) (Φ y) ∧ aux_sym_2804 D (Φ y) ≤ 2 ^ (2 * s)

omit [Val] in
private lemma sum_le_of_card_lem_6 {κ : Type} [Fintype κ] {f : κ → aux_sym_7418} {a c : ℕ} (h : ∀ k, aux_sym_2804 D (f k) ≤ 2 ^ c)
    (ha : Fintype.card κ ≤ 2 ^ a) : aux_sym_2804 D (∑ k, f k) ≤ 2 ^ (a + c) := by
  refine (sum_le_of_finset_lem_74 _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_)
  rw [nsmul_eq_mul, card_univ, pow_add]
  gcongr
  exact_mod_cast ha

namespace aux_sym_9917
lemma mono (h : aux_sym_9917 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : aux_sym_9917 D i s' Ψ := by
  refine ⟨aux_sym_5976.mono h.1 hs e, fun y => ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
lemma aux_decl_8 {p : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) : aux_sym_9917 D i s fun x => aux_sym_294 (p x) := by
  refine ⟨h, fun y => ⟨?_, (aux_le_lem_3759 _).trans (one_le_pow₀ one_le_two)⟩⟩
  show AuxNs6840 i (i + 1) (aux_sym_294 (p y))
  by_cases hp : p y
  · rw [aux_eq_lem_2840 hp]; simpa using AuxNs6840.aux_lem_279 (lo := i) (hi := i + 1) 1
  · rw [aux_sym_7818 hp]; exact AuxNs6840.aux_sym_256
lemma comp {κ : Type} (h : aux_sym_9917 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, aux_sym_9419 fun x => g x j) :
    aux_sym_9917 D i s fun x => Φ (g x) :=
  ⟨h.1.comp hg, fun x => h.2 (g x)⟩
lemma mul (h : aux_sym_9917 D i s Φ) (h' : aux_sym_9917 D i s' Ψ) : aux_sym_9917 D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  calc aux_sym_2804 D (Φ y * Ψ y) ≤ aux_sym_2804 D (Φ y) * aux_sym_2804 D (Ψ y) := aux_le_lem_1846
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * s') := mul_le_mul (h.2 y).2 (h'.2 y).2 (aux_sym_6881 _ _) (by positivity)
    _ = 2 ^ (2 * (s + s')) := by rw [mul_add, pow_add]
lemma aux_sym_39 [Fintype B] {Φ : (ι ⊕ B → F) → aux_sym_7418} (h : aux_sym_9917 D i s Φ) :
    aux_sym_9917 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  refine ⟨card_sum_lem_7 h.1, fun y => ⟨AuxNs6840.aux_sym_39 fun b _ => (h.2 _).1, ?_⟩⟩
  refine (sum_le_of_card_lem_6 (a := Fintype.card B) (fun b => (h.2 _).2) (by simp)).trans
    (pow_le_pow_right₀ one_le_two (by omega))
lemma aux_decl_306 [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_9917 D i s (Φ j)) :
    aux_sym_9917 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨card_sum_lem_6 fun j => (h j).1, fun y => ⟨AuxNs6840.aux_sym_39 fun j _ => ((h j).2 y).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card J) with aux_sym_5952 | aux_sym_5952
  · have := Fintype.card_eq_zero_iff.mp aux_sym_5952
    simp
  refine (sum_le_of_card_lem_6 (a := Fintype.card J) (fun j => ((h j).2 y).2) Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end aux_sym_9917

end
end aux_sym_4249.AuxNs385.AuxNs4452
