module

public import Proofs.Finset.FinsetCardOption26

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs2194
variable {D X Λ C aux_sym_5128 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option aux_sym_5128)) (op : X → C → (Λ → W) → aux_sym_7418)

def aux_sym_6977 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma aux_eq_lem_12196 (k : D) (b : Bool) (o : X) : aux_sym_6977 π k b (aux_sym_9551 π k b o) = o := by
  cases b <;> simp [aux_sym_6977, aux_sym_9551]
lemma aux_eq_lem_2931 (k : D) (b : Bool) (v : X) : aux_sym_9551 π k b (aux_sym_6977 π k b v) = v := by
  cases b <;> simp [aux_sym_6977, aux_sym_9551]

def aux_sym_4236 (aux_sym_5128 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (aux_sym_5128 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, aux_sym_6977 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def aux_sym_8631 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → aux_sym_7418 :=
  if i.2.2 < t then fun w => aux_sym_294 (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def aux_sym_3238 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (aux_sym_5128 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => aux_sym_4236 π aux_sym_5128 v i (m i.1 (aux_sym_6977 π i.1 i.2.1 v))
def aux_sym_7660 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → aux_sym_7418 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => aux_sym_8631 cl W i (m i.1 (aux_sym_6977 π i.1 i.2.1 v))

lemma aux_iff_lem_1002 (v i) (t : D × X × Fin z) (b : Bool) : aux_sym_3238 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (aux_sym_9551 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  obtain ⟨k', o, j'⟩ := t
  rcases i with i | ⟨k, c, j⟩ <;> simp [aux_sym_3238, aux_sym_4236]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp [aux_eq_lem_2931, h]
  · rintro ⟨h, rfl, rfl, rfl, rfl⟩
    simp [aux_eq_lem_12196, h]

lemma aux_iff_lem_602 (t : D × X × Fin z) :
    (∀ b v i, aux_sym_3238 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 := by
  simp only [ne_eq, aux_iff_lem_1002, not_and]
  exact ⟨fun h hp => h true _ _ hp rfl, fun h _ _ _ hp _ => h hp⟩

lemma aux_ne_lem_203 (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), aux_sym_3238 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, aux_sym_3238 π m st v i ≠ some (some (.inr (t, b))) := by
  by_cases h : t.2.2 < m t.1 t.2.1 <;> simp [ExistsUnique, aux_iff_lem_1002, h]

lemma aux_eq_lem_16286 {o : aux_sym_5128} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), aux_sym_3238 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨⟨v, i⟩, hp, hu⟩ := h
  refine ⟨(v, .inl i), by simp [aux_sym_3238, hp], ?_⟩
  rintro ⟨v', i' | i'⟩ h' <;> simp [aux_sym_3238, aux_sym_4236] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (v', i') h')
  rfl

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma sum_le_lem_279 :
    ∑ v, aux_sym_5 (fun i : D × Bool × Fin z => i.2.2 < m i.1 (aux_sym_6977 π i.1 i.2.1 v)) ≤
      2 * ∑ k, ∑ o, m k o := by
  simp only [sum_eq_lem_362]
  simp only [aux_eq_lem_13941, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun b _ =>
    Nat.min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fintype.sum_bool, Equiv.sum_comp (aux_sym_6977 π k true) (m k),
    Equiv.sum_comp (aux_sym_6977 π k false) (m k), two_mul]

private lemma aux_lem_72 {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, .inl a) → q v a)
    (h2 : ∀ v i, p (v, .inr i) → i.2.2 < m i.1 (aux_sym_6977 π i.1 i.2.1 v)) :
    aux_sym_5 p ≤ ∑ v, aux_sym_5 (q v) + 2 * ∑ k, ∑ o, m k o :=
  (sum_eq_lem_362 p).trans_le ((sum_le_sum fun v _ => (aux_eq_lem_13373 _).trans_le
    (add_le_add (aux_lem_21254 (h1 v)) (aux_lem_21254 (h2 v)))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left (sum_le_lem_279 π m) _))

lemma aux_le_lem_100 : aux_sym_5 (fun p : X × _ => aux_sym_3238 (z := z) π m st p.1 p.2 ≠ none) +
    aux_sym_5 (fun p : X × _ => aux_sym_7660 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (aux_sym_5 (st v · ≠ none) + aux_sym_5 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (aux_lem_72 π m (q := fun v => (st v · ≠ none)) ?_ ?_)
    (aux_lem_72 π m (q := fun v => (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]; omega)
  all_goals (intro v a h; contrapose h; simp_all [aux_sym_3238, aux_sym_7660, aux_sym_4236, aux_sym_8631, funext_iff])

lemma sum_le_lem_150 :
    aux_sym_5 (fun p : X × _ => ∃ t, aux_sym_3238 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (aux_lem_72 π m (q := fun _ (_ : Λ) => False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩; by_contra h'; simp_all [aux_sym_3238, aux_sym_4236])

variable [Fintype W] [Zero W]
lemma aux_sym_2433 (x : aux_sym_5128 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, aux_sym_294 (∀ i, aux_sym_305 (Sum.elim x fun t => y t.1) (aux_sym_3238 π m st v i) (w i)) *
      ∏ c, aux_sym_7660 π cl m op v c w =
      ∑ w, aux_sym_294 (∀ i, aux_sym_305 x (st v i) (w i)) * (∏ c, op v c w) *
        aux_sym_294 (∀ k b (j : Fin z), j < m k (aux_sym_6977 π k b v) → w (cl k b j) = y (k, aux_sym_6977 π k b v, j)) := by
  simp only [sum_eq_lem_922]
  refine sum_congr rfl fun u _ => ?_
  have hS : ∀ u', (∀ i, aux_sym_305 (Sum.elim x fun t => y t.1) (aux_sym_3238 π m st v i) (Sum.elim u u' i)) ↔
      (u' = fun n => if n.2.2 < m n.1 (aux_sym_6977 π n.1 n.2.1 v) then y (n.1, aux_sym_6977 π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, aux_sym_305 x (st v i) (u i) := by
    intro u'
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, aux_sym_3238, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun i => ?_)
    · simp only [aux_sym_4236]
      split_ifs <;> simp [aux_sym_305]
    · rcases st v i with _ | _ | o <;> simp [aux_sym_305]
  simp only [hS, ← aux_eq_lem_2442, mul_assoc, sum_eq_lem_921, Fintype.prod_sum_type]
  simp only [aux_sym_7660, Sum.elim_inl, Sum.elim_inr, aux_sym_8631, ite_apply, Pi.one_apply, ← prod_eq_lem_128,
    Fintype.prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma sum_eq_zero_lem_34 (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (aux_sym_294 ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (aux_sym_6977 π k b v) → a v (cl k b j) = y (k, aux_sym_6977 π k b v, j)) : aux_sym_7418) =
      aux_sym_294 (∀ k o (j : Fin z), j < m k o →
        a (aux_sym_9551 π k false o) (cl k false j) = a (aux_sym_9551 π k true o) (cl k true j)) := by
  refine sum_eq_lem_771 (fun y ⟨_, hy⟩ k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a (aux_sym_9551 π t.1 false t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht => if_neg ht, fun v k b j hj => ?_⟩, fun y' ⟨h0, hy'⟩ => funext fun ⟨k, o, j⟩ => ?_⟩
  · rw [hy _ k false j, hy _ k true j, aux_eq_lem_12196, aux_eq_lem_12196] <;> rwa [aux_eq_lem_12196]
  · cases b <;> simp only [if_pos hj, aux_eq_lem_2931, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, aux_eq_lem_12196]
      rwa [aux_eq_lem_12196]
    · exact h0 _ hj

lemma aux_sym_42 (x : aux_sym_5128 → W) :
    ∑ a : X → Λ → W, (∏ v, aux_sym_294 (∀ i, aux_sym_305 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      aux_sym_294 (∀ k o (j : Fin z), j < m k o →
        a (aux_sym_9551 π k false o) (cl k false j) = a (aux_sym_9551 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      aux_sym_294 (∀ t, (∀ b v i, aux_sym_3238 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, aux_sym_294 (∀ i, aux_sym_305 (Sum.elim x fun t => y t.1) (aux_sym_3238 π m st v i) (w i)) *
        ∏ c, aux_sym_7660 π cl m op v c w := by
  simp only [aux_sym_2433, aux_iff_lem_602, ← sum_prod_eq_lem_34, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, prod_eq_lem_128]
  rw [← sum_eq_zero_lem_34 π cl m a, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← aux_eq_lem_2442]
  ring

end AuxNs2194

lemma sum_le_of_card_lem_14 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p => (m p.1 p.2 : ℝ))
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul] at this
  have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans h')
    (by positivity)
  rw [le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

lemma AuxStruct4.aux_sym_7055 {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : AuxStruct4 m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    AuxNs4362 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    aux_lem_18852 (V₀ := Val.aux_sym_209) c h2⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
