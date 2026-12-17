module

public import Proofs.Finset.FinsetCardOption26

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs2204

section h_step_36654
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def aux_sym_90 (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma sum_le_lem_162 (w : I → ℕ) (i : I) :
    aux_sym_90 w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, aux_sym_90, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma aux_le_lem_203 (h : Fintype.equivFin I i < Fintype.equivFin I i') : aux_sym_90 w i + w i ≤ aux_sym_90 w i' := by
  rw [sum_le_lem_162, aux_sym_90]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma sum_le_lem_241 (w : I → ℕ) (i : I) : aux_sym_90 w i + w i ≤ ∑ i, w i := by
  rw [sum_le_lem_162]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma aux_eq_lem_1953 (hk : k < w i) (hk' : k' < w i') (h : aux_sym_90 w i + k = aux_sym_90 w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := aux_le_lem_203 (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := aux_le_lem_203 (w := w) e; omega

lemma lt_of_sum_lem (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ aux_sym_90 w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨aux_sym_90 w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (sum_le_lem_241 w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : aux_sym_90 w i + k = aux_sym_90 w i' + k' := congrArg Fin.val h
    obtain rfl := aux_eq_lem_1953 k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end h_step_36654

variable {𝓦 : AuxNs4427} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def aux_sym_10485 (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma aux_eq_lem_1098 {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : aux_sym_10485 en sl θ v (p, sl a) = θ a p := by
  simp only [aux_sym_10485, ite_eq_left h, hi.extend_apply]

lemma sum_eq_zero_lem_15 {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → aux_sym_7418) : ∑ θ : S → P → 𝓦.W, Φ (aux_sym_10485 en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, aux_sym_294 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        aux_sym_294 (AuxStruct114 en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (aux_sym_10485 (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← aux_eq_lem_1098 (en := en) hi θ ⟨true, rfl⟩, h, aux_eq_lem_1098 hi θ' ⟨true, rfl⟩]
  · by_contra aux_sym_8036
    have aux_sym_8407 := aux_lem_23864 (right_ne_zero_of_mul aux_sym_8036)
    have aux_sym_6691 := aux_lem_23864 (left_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_8036))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [aux_eq_lem_1098 hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(aux_sym_8407 p _ hQ.2).symm, rfl]
    · rw [aux_sym_6691 v (p, s) hQ, aux_sym_10485]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [aux_eq_lem_2840, aux_eq_lem_2840, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [aux_eq_lem_1098 hi _ ⟨false, rfl⟩, aux_eq_lem_1098 hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [aux_sym_10485]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def aux_sym_2944 (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma aux_lem_18741 {n : ℕ} (h : n < z) : (aux_sym_2944 z n : ℕ) = n := Nat.mod_eq_of_lt h

def auxDef_2657 (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → aux_sym_7418) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : aux_sym_7418 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, aux_sym_2944 z (o + q.2))) else 1

lemma aux_lem_16580 (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → aux_sym_7418} (hA : ∀ v, 𝓦.aux_sym_6738 _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.aux_sym_6738 (Λ ⊕ P × Fin z) (auxDef_2657 eg A on o v) := by
  unfold auxDef_2657
  by_cases h : on
  · simpa only [h, ite_true] using AuxNs4427.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.aux_sym_2745 1 (.inr rfl)

lemma card_sum_lt_lem_2 (eg : V → E → P) (h_step_7586 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → aux_sym_7418) (hA : ∀ i v, 𝓦.aux_sym_6738 _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h_step_12873 : M ≤ z) :
    aux_sym_2508 (card V * (card P * M + aux_sym_5 on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v := by
  refine ⟨fun v i => aux_lem_16580 eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (aux_lem_21254 fun i hi => ?_), fun x => ?_⟩
  · rw [sum_eq_lem_362]
    refine sum_le_card_nsmul _ _ _ fun p _ => (aux_lem_21254 fun s h => h.2).trans ?_
    simp [aux_eq_lem_13941, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => aux_sym_2944 z (aux_sym_90 wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have h_step_29108 : ∀ a : Σ i : {i // on i}, Fin (m i), aux_sym_90 wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ sum_le_lem_241 wd a.1)
  have val : ∀ a, (sl a : ℕ) = aux_sym_90 wd a.1 + a.2 := fun a => aux_lem_18741 ((h_step_29108 a).trans_le h_step_12873)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (aux_eq_lem_1953 (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ h_step_29108 a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := lt_of_sum_lem (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prod_eq_lem_128, id]
  rw [← sum_eq_zero_lem_15 hi hr fun y => ∏ v, ∏ i, auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → aux_sym_7418, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, auxDef_2657, ← sum_prod_eq_lem_5]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (aux_eq_lem_1098 hi θ (h_step_7586 v e) ⟨i, k⟩).symm

lemma aux_sym_2508.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → aux_sym_7418} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → aux_sym_7418} (h : aux_sym_2508 N en n g cl lv op) (aux_sym_8494 : I → Prop) :
    aux_sym_2508 (N + card V * aux_sym_5 aux_sym_8494) en n (fun x => aux_sym_294 (∀ i, ¬ aux_sym_8494 i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => aux_sym_294 (¬ aux_sym_8494 i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.aux_sym_2745 _ (by by_cases h : aux_sym_8494 i; exacts [.inl (aux_sym_7818 (not_not.2 h)), .inr (aux_eq_lem_2840 h)])
  · simp only [aux_eq_lem_13373, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => aux_lem_21254 fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => aux_eq_lem_2840 h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prod_eq_lem_128,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end AuxNs2204

end
end aux_sym_4249.AuxNs385.AuxNs429
