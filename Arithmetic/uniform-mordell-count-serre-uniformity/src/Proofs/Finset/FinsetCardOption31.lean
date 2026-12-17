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
variable {D X Λ C aux_sym_5128 W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option aux_sym_5128)) (op : X → C → (Λ → W) → aux_sym_7418)

def aux_sym_6977 (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma aux_eq_lem_12196 (k : D) (b : Bool) (o : X) : aux_sym_6977 π k b (aux_sym_9551 π k b o) = o := by cases b <;> simp [aux_sym_6977, aux_sym_9551]
lemma aux_eq_lem_2931 (k : D) (b : Bool) (v : X) : aux_sym_9551 π k b (aux_sym_6977 π k b v) = v := by cases b <;> simp [aux_sym_6977, aux_sym_9551]

def aux_sym_4236 (aux_sym_5128 : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (aux_sym_5128 ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, aux_sym_6977 π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def aux_sym_8631 (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → aux_sym_7418 :=
  if i.2.2 < t then fun w => aux_sym_294 (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def aux_sym_3238 (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (aux_sym_5128 ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => aux_sym_4236 π aux_sym_5128 v i (m i.1 (aux_sym_6977 π i.1 i.2.1 v))
def aux_sym_7660 (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → aux_sym_7418 :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => aux_sym_8631 cl W i (m i.1 (aux_sym_6977 π i.1 i.2.1 v))

lemma aux_iff_lem_1002 (v i) (t : D × X × Fin z) (b : Bool) : aux_sym_3238 π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (aux_sym_9551 π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [aux_sym_3238, aux_sym_4236, aux_eq_lem_12196, h]⟩
  rcases i with i | i
  · simp [aux_sym_3238] at h
  · simp only [aux_sym_3238, aux_sym_4236, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [aux_eq_lem_2931]⟩

lemma aux_iff_lem_602 (t : D × X × Fin z) :
    (∀ b v i, aux_sym_3238 π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((aux_iff_lem_1002 ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((aux_iff_lem_1002 ..).1 e).1⟩

lemma aux_ne_lem_203 (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), aux_sym_3238 π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, aux_sym_3238 π m st v i ≠ some (some (.inr (t, b))) := by
  rw [aux_iff_lem_602]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (aux_iff_lem_1002 ..).2 ⟨h, rfl⟩, fun p hp => ((aux_iff_lem_1002 ..).1 hp).2⟩

lemma aux_eq_lem_16286 {o : aux_sym_5128} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), aux_sym_3238 π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [aux_sym_3238] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [aux_sym_3238] using hq)
    rfl
  · simp [aux_sym_3238, aux_sym_4236] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma sum_le_lem_279 : ∑ v, aux_sym_5 (fun i : D × Bool × Fin z => i.2.2 < m i.1 (aux_sym_6977 π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [sum_eq_lem_362]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (aux_sym_6977 π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [aux_eq_lem_13941, Fin.card_filter_val_lt]; exact min_le_right ..

lemma aux_le_lem_100 : aux_sym_5 (fun p : X × _ => aux_sym_3238 (z := z) π m st p.1 p.2 ≠ none) +
    aux_sym_5 (fun p : X × _ => aux_sym_7660 π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (aux_sym_5 (st v · ≠ none) + aux_sym_5 (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := sum_le_lem_279 (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (aux_sym_5 (st v · ≠ none) + aux_sym_5 (op v · ≠ 1)))).trans (by omega))
  simp only [sum_eq_lem_362 (α := X), aux_eq_lem_13373, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (aux_lem_21254 (by simp [aux_sym_3238]))
    (aux_lem_21254 fun j => mt fun e => ?_)) (add_le_add (aux_lem_21254 (by simp [aux_sym_3238, aux_sym_4236])) (aux_lem_21254 fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [aux_sym_7660, Sum.elim_inl, e]
  rfl

lemma sum_le_lem_150 : aux_sym_5 (fun p : X × _ => ∃ t, aux_sym_3238 (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (sum_le_lem_279 (z := z) π m)
  simp only [sum_eq_lem_362 (α := X), aux_eq_lem_13373]
  exact sum_le_sum fun v _ => (add_le_add ((aux_lem_21254 (by simp [aux_sym_3238])).trans_eq aux_eq_zero_lem_1567) le_rfl).trans
    ((zero_add _).trans_le (aux_lem_21254 (by simp +contextual [aux_sym_3238, aux_sym_4236])))

variable [Fintype W] [Zero W]
lemma aux_sym_2433 (x : aux_sym_5128 → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, aux_sym_294 (∀ i, aux_sym_305 (Sum.elim x fun t => y t.1) (aux_sym_3238 π m st v i) (w i)) * ∏ c, aux_sym_7660 π cl m op v c w =
      ∑ w, aux_sym_294 (∀ i, aux_sym_305 x (st v i) (w i)) * (∏ c, op v c w) *
        aux_sym_294 (∀ k b (j : Fin z), j < m k (aux_sym_6977 π k b v) → w (cl k b j) = y (k, aux_sym_6977 π k b v, j)) := by
  have e1 : ∀ s w, aux_sym_305 (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ aux_sym_305 x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, aux_sym_305 (Sum.elim x fun t : _ × Bool => y t.1) (aux_sym_4236 π aux_sym_5128 v i t) w ↔
      w = if i.2.2 < t then y (i.1, aux_sym_6977 π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold aux_sym_4236
    split_ifs <;> rfl
  rw [sum_eq_lem_922]
  refine sum_congr rfl fun w _ => ?_
  have aux_sym_7858 : ∀ (g : D × Bool × Fin z → W) (f : _ → aux_sym_7418), ∑ u : _ → W, aux_sym_294 (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_eq_lem_921]
  simp only [Sum.forall, aux_sym_3238, aux_sym_7660, Sum.elim_inl, Sum.elim_inr, e1, e2, ← aux_eq_lem_2442, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, aux_sym_7858]
  refine congrArg _ (congrArg _ ?_)
  rw [aux_eq_lem_4920 (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (aux_sym_6977 π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, aux_sym_6977 π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_eq_lem_128]
  refine prod_congr rfl fun i _ => ?_
  unfold aux_sym_8631
  split_ifs with e <;> simp [e]

lemma sum_eq_zero_lem_34 (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (aux_sym_294 ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (aux_sym_6977 π k b v) → a v (cl k b j) = y (k, aux_sym_6977 π k b v, j)) : aux_sym_7418) =
      aux_sym_294 (∀ k o (j : Fin z), j < m k o → a (aux_sym_9551 π k false o) (cl k false j) = a (aux_sym_9551 π k true o) (cl k true j)) := by
  refine sum_eq_lem_771 (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (aux_sym_9551 π k b o) k b j (by rwa [aux_eq_lem_12196])
    rw [k, k, aux_eq_lem_12196, aux_eq_lem_12196]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [aux_eq_lem_2931] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma aux_sym_42 (x : aux_sym_5128 → W) :
    ∑ a : X → Λ → W, (∏ v, aux_sym_294 (∀ i, aux_sym_305 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      aux_sym_294 (∀ k o (j : Fin z), j < m k o → a (aux_sym_9551 π k false o) (cl k false j) = a (aux_sym_9551 π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, aux_sym_294 (∀ t, (∀ b v i, aux_sym_3238 π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, aux_sym_294 (∀ i, aux_sym_305 (Sum.elim x fun t => y t.1) (aux_sym_3238 π m st v i) (w i)) *
        ∏ c, aux_sym_7660 π cl m op v c w := by
  simp only [aux_sym_2433, aux_iff_lem_602, ← sum_prod_eq_lem_34, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_eq_zero_lem_34, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => aux_sym_294 _), prod_eq_lem_128, mul_left_comm, aux_eq_lem_2442]

end AuxNs2194

lemma sum_le_of_card_lem_14 {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have aux_sym_5336 : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at aux_sym_5336
  exact_mod_cast aux_sym_5336

lemma AuxStruct4.aux_sym_7055 {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : AuxStruct4 m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    AuxNs4362 e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @aux_lem_18852 Val.aux_sym_209 _ _ _ _ c h2⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
