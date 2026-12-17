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
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [aux_sym_90, hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · obtain rfl := (Fintype.equivFin I).injective h
    simp
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma aux_le_lem_203 (h : Fintype.equivFin I i < Fintype.equivFin I i') : aux_sym_90 w i + w i ≤ aux_sym_90 w i' := by
  rw [sum_le_lem_162, aux_sym_90]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_lt h) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma sum_le_lem_241 (w : I → ℕ) (i : I) : aux_sym_90 w i + w i ≤ ∑ i, w i := by
  rw [sum_le_lem_162]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

lemma aux_eq_lem_1953 (hk : k < w i) (hk' : k' < w i') (h : aux_sym_90 w i + k = aux_sym_90 w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := aux_le_lem_203 (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := aux_le_lem_203 (w := w) h'; omega

lemma lt_of_sum_lem (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ aux_sym_90 w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨aux_sym_90 w a.1 + a.2, by have := sum_le_lem_241 w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : aux_sym_90 w i + k = aux_sym_90 w i' + k' := congrArg Fin.val h
    obtain rfl := aux_eq_lem_1953 k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end h_step_36654

variable {𝓦 : AuxNs4427} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def aux_sym_10485 (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma aux_eq_lem_1098 {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : aux_sym_10485 en sl θ v (p, sl a) = θ a p := by
  simp [aux_sym_10485, h, hi.extend_apply]

lemma sum_eq_zero_lem_15 {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → aux_sym_7418) : ∑ θ : S → P → 𝓦.W, Φ (aux_sym_10485 en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, aux_sym_294 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        aux_sym_294 (AuxStruct114 en (fun _ => M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → aux_sym_10485 en sl θ v s = 0 := by
    intro θ v s hs
    unfold aux_sym_10485
    split_ifs with aux_sym_6589
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hs ⟨aux_sym_6589, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, AuxStruct114 en (fun _ => M) (aux_sym_10485 en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [aux_eq_lem_1098 hi θ ⟨false, rfl⟩, aux_eq_lem_1098 hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (aux_sym_10485 en sl) (fun θ _ θ' _ h => ?_) (by simp [Set.MapsTo])
    (fun y _ hy => ?_) (fun θ _ => ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [aux_eq_lem_1098 hi θ ⟨false, rfl⟩, aux_eq_lem_1098 hi θ' ⟨false, rfl⟩] at this
  · by_contra aux_sym_8036
    have h1 := aux_lem_23864 (left_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_8036))
    have h2 := aux_lem_23864 (right_ne_zero_of_mul aux_sym_8036)
    refine hy ⟨fun a p => y (en p true) (p, sl a), by simp, funext fun v => funext fun s => ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [aux_eq_lem_1098 hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [aux_eq_lem_2840 (h0 θ), aux_eq_lem_2840 (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def aux_sym_2944 (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma aux_lem_18741 {n : ℕ} (h : n < z) : (aux_sym_2944 z n : ℕ) = n := by
  simp [aux_sym_2944, Nat.mod_eq_of_lt h]

def auxDef_2657 (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → aux_sym_7418) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : aux_sym_7418 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, aux_sym_2944 z (o + q.2))) else 1

lemma aux_lem_16580 (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → aux_sym_7418} (hA : ∀ v, 𝓦.aux_sym_6738 _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.aux_sym_6738 (Λ ⊕ P × Fin z) (auxDef_2657 eg A on o v) := by
  unfold auxDef_2657
  split_ifs
  · exact AuxNs4427.comp (hA v) _
  · exact 𝓦.aux_sym_2745 1 (.inr rfl)

lemma card_sum_lt_lem_2 (eg : V → E → P) (h_step_7586 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → aux_sym_7418) (hA : ∀ i v, 𝓦.aux_sym_6738 _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h_step_12873 : M ≤ z) :
    aux_sym_2508 (card V * (card P * M + aux_sym_5 on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h => by rw [hw, ite_eq_left h]
  have hle : ∀ i, aux_sym_90 wd i + wd i ≤ M := fun i => hM ▸ sum_le_lem_241 wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => aux_sym_2944 z (aux_sym_90 wd a.1.1 + a.2)
  have aux_sym_8119 : ∀ a, (sl a : ℕ) = aux_sym_90 wd a.1.1 + a.2 := fun a => aux_lem_18741 (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [aux_sym_8119] at h
    obtain rfl : i = i' := Subtype.ext (aux_eq_lem_1953 (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [aux_sym_8119]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := lt_of_sum_lem (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h => by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [aux_sym_8119]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v w = 1 := fun _ _ _ hn => ite_eq_right hn
  refine ⟨fun v i => aux_lem_16580 eg (hA i) _ _ v, ?_, fun x => ?_⟩
  ·
    have hl : ∀ v, aux_sym_5 (fun s : P × Fin z => (∃ b, en s.1 b = v) ∧ s.2 < M) ≤ card P * M := fun v => by
      rw [sum_eq_lem_362]
      calc _ ≤ ∑ p : P, aux_sym_5 (fun j : Fin z => (j : ℕ) < M) :=
            Finset.sum_le_sum fun p _ => aux_lem_21254 fun j h => h.2
        _ = card P * M := by simp [aux_eq_lem_13941, Fin.card_filter_val_lt, min_eq_right h_step_12873]
    have ho : ∀ v, aux_sym_5 (fun i => auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v ≠ 1) ≤ aux_sym_5 on := fun v =>
      aux_lem_21254 fun i h => by_contra fun hn => h (funext fun w => hoff i v w hn)
    calc _ ≤ ∑ v : V, (card P * M + aux_sym_5 on) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hl v) (ho v)
      _ = _ := by simp
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v (Sum.elim (x v) (aux_sym_10485 en sl θ v)) =
          A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [auxDef_2657, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact aux_eq_lem_1098 hi θ (h_step_7586 v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, aux_sym_294 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v (Sum.elim (x v) (y v))) *
              aux_sym_294 (AuxStruct114 en (fun _ => M) y) :=
          Finset.sum_congr rfl fun y _ => by
            simp only [Finset.prod_mul_distrib, aux_sym_4249.AuxNs385.prod_eq_lem_128, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, auxDef_2657 eg (A i) (on i) (aux_sym_90 wd i) v (Sum.elim (x v) (aux_sym_10485 en sl θ v)) :=
          (sum_eq_zero_lem_15 hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn =>
              h (Finset.prod_eq_one fun v _ => hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1)) :=
          sum_prod_eq_lem_5 (U := fun i : {i // on i} => Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) => ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn => h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

lemma aux_sym_2508.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → aux_sym_7418} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → aux_sym_7418} (h : aux_sym_2508 N en n g cl lv op) (aux_sym_8494 : I → Prop) :
    aux_sym_2508 (N + card V * aux_sym_5 aux_sym_8494) en n (fun x => aux_sym_294 (∀ i, ¬ aux_sym_8494 i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => aux_sym_294 (¬ aux_sym_8494 i) := by
  refine ⟨fun v c => ?_, ?_, fun x => ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.aux_sym_2745 (aux_sym_294 (¬ aux_sym_8494 i)) ?_
      by_cases hb : aux_sym_8494 i <;> simp [aux_sym_294, hb]
  · dsimp only
    have hb : ∀ v, aux_sym_5 (fun c : C ⊕ I => c.elim (op v) (fun i _ => aux_sym_294 (¬ aux_sym_8494 i)) ≠ 1) ≤
        aux_sym_5 (op v · ≠ 1) + aux_sym_5 aux_sym_8494 := fun v => by
      rw [aux_eq_lem_13373]
      exact Nat.add_le_add_left (aux_lem_21254 fun i hi => by_contra fun hb => hi (funext fun _ => by simp [aux_sym_294, hb])) _
    calc _ ≤ ∑ v, (aux_sym_5 (lv v) + aux_sym_5 (op v · ≠ 1) + aux_sym_5 aux_sym_8494) :=
          Finset.sum_le_sum fun v _ => by have := hb v; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.add_le_add_right h.2.1 _
  · dsimp only
    rw [h.2.2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      aux_sym_4249.AuxNs385.prod_eq_lem_128, forall_const]
    ring

end AuxNs2204

end
end aux_sym_4249.AuxNs385.AuxNs429
