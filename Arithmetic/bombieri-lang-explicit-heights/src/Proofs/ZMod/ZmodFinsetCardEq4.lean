module

public import Proofs.Matrix.MatrixLogFinset3

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

lemma aux_eq_lem_3576 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F}, (∀ i, aux_sym_9419 (a · i)) →
    (∀ i, aux_sym_9419 (b · i)) → (∀ i, aux_sym_9419 (c · i)) → aux_sym_9419 ci →
    aux_sym_5976 (6 * n + 1) fun x => aux_sym_294 (aux_sym_8261 (c x) = aux_sym_8261 (a x) + aux_sym_8261 (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => aux_lem_33111 (aux_sym_8141 hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [aux_sym_4844]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
    refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413
      (aux_sym_8141 (v false) ((ha 0).aux_sym_9758 Sum.inl) ((hb 0).aux_sym_9758 Sum.inl) fun e p q => e = p + q) (aux_lem_26413
      (aux_sym_8141 (v false) (v true) ((ha 0).aux_sym_9758 Sum.inl) fun e c i => e = 0 → c = i) (aux_lem_26413
      (aux_sym_8141 (v false) (v true) (hi.aux_sym_9758 Sum.inl) fun e c q => e = 1 → c = q)
      (aux_sym_8141 (v false) ((hc 0).aux_sym_9758 Sum.inl) (hi.aux_sym_9758 Sum.inl) fun e c q => c = e + q))))
      (ih (fun i => (ha i.succ).aux_sym_9758 Sum.inl) (fun i => (hb i.succ).aux_sym_9758 Sum.inl)
        (fun i => (hc i.succ).aux_sym_9758 Sum.inl) (v true)))
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0)) fun x u => ?_)
      (by simp; omega)
    have e : ∀ c : Fin (n + 1) → F, aux_sym_8261 c = (c 0).val + 2 * aux_sym_8261 fun i => c i.succ := fun c => by
      simp only [aux_sym_4844, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool, cond]
    generalize (aux_sym_8261 fun i => a x i.succ) = A, (aux_sym_8261 fun i => b x i.succ) = B, (aux_sym_8261 fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y, u true = z
    have k : ∀ p q r i y z : F, y = p + q ∧ (y = 0 → z = p) ∧ (y = 1 → z = i) ∧ r = y + i ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r.val + 2 * z.val = p.val + q.val + i.val := by decide
    have aux_sym_5555 : ∀ p q i : F, (if p = q then p else i).val = (p.val + q.val + i.val) / 2 := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    have := ZMod.val_lt r
    rw [h.2, aux_sym_5555]; omega

def aux_sym_1771 {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ := #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma card_eq_lem_85 {J : Type} [Fintype J] (S : J → Prop) : aux_sym_1771 S (card J) = #{j | S j} := by simp [aux_sym_1771]
lemma card_eq_lem_134 {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, aux_sym_9419 (act · j)) (hr : ∀ t k, aux_sym_9419 (r · t k)) :
    aux_sym_5976 ((card J + 1) * (6 * w + 1)) fun x =>
      aux_sym_294 (∀ t, aux_sym_8261 (r x t) = aux_sym_1771 (act x · = 1) t) := by
  let e := Fintype.equivFin J
  have z : ∀ i : Fin w, aux_sym_9419 fun _ : ι → F => (0 : Fin w → F) i := fun _ => aux_sym_9419.const _
  refine aux_lem_33111 (aux_lem_18852 (aux_lem_26413 (aux_eq_lem_3576 w z z (hr 0) (aux_sym_9419.const 0)) (card_lem_107 fun t : Fin (card J) =>
    aux_eq_lem_3576 w (hr t.castSucc) z (hr t.succ) (ha (e.symm t)))) (by simp [add_mul, add_comm])) fun x => aux_eq_lem_4920 ?_
  have k : ∀ t : Fin (card J), aux_sym_1771 (act x · = 1) (t + 1) =
      aux_sym_1771 (act x · = 1) t + (act x (e.symm t)).val := fun t => by
    have : (act x (e.symm t)).val = ∑ j, if j = e.symm t then (if act x j = 1 then 1 else 0) else 0 := by
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (act x (e.symm t)) with c | c <;> simp [c, ZMod.val_one]
    simp only [this, aux_sym_1771, card_filter, ← sum_add_distrib, Equiv.eq_symm_apply, Fin.ext_iff]
    exact sum_congr rfl fun j _ => by grind
  have z0 : aux_sym_8261 (0 : Fin w → F) = 0 := by simp [aux_sym_4844]
  simp only [z0, ZMod.val_zero, add_zero]
  refine ⟨fun h => ⟨by simp [h, aux_sym_1771], fun t => by rw [h, h]; exact k t⟩, fun h t => ?_⟩
  induction t using Fin.induction with
  | zero => simp [h.1, aux_sym_1771]
  | succ t ih => rw [h.2, ih]; exact (k t).symm

theorem aux_lem_776 : AuxNs118 := fun ι J Kv _ _ σ n act val out aux_sym_5952 ha aux_sym_6589 ho => by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact aux_lem_33111 aux_lem_2250 fun x => by simp
  let e := Fintype.equivFin J
  let B := Fin (card J + 1) × Fin (σ + 1) ⊕ Fin n
  have w : ∀ t, aux_sym_9419 fun x : ι ⊕ B → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have hlt : ∀ m ≤ card J + n, aux_sym_8261 (aux_sym_7789 (σ + 1) m) = m := fun m hm => aux_sym_845 (by rw [pow_succ]; omega)
  have hc : ∀ (p : J → Prop) t, aux_sym_1771 p t ≤ card J + n := fun p t => (card_le_univ _).trans (by omega)
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413 (card_eq_lem_134 (fun j => (ha j).aux_sym_9758 Sum.inl) fun t k => w (.inl (t, k)))
    (card_lem_107 fun i : Fin n => AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 (σ + 1) (fun k => aux_sym_9419.const (aux_sym_7789 (σ + 1) i k))
      (fun k => w (.inl (.last _, k))) (aux_sym_9419.const 0) (w (.inr i)))) (aux_lem_26413
    (card_lem_107 fun i : Fin n × Kv => aux_sym_8141 (w (.inr i.1)) ((ho i.1 i.2).aux_sym_9758 Sum.inl) (aux_sym_9419.const 0)
      fun a b _ => a ≠ 1 → b = 0)
    (aux_lem_16536 _ (J ⊕ Fin n) (Bool × Fin (σ + 1)) Kv σ
      (fun x j k => j.elim (fun j => cond k.1 (x (.inr (.inl ((e j).castSucc, k.2))))
        (if act (fun i => x (.inl i)) j = 1 then 0 else aux_sym_7789 (σ + 1) (e j + 1) k.2))
        fun i : Fin n => cond k.1 (aux_sym_7789 (σ + 1) i k.2) 0)
      (fun x j => j.elim (val fun i => x (.inl i)) (out fun i => x (.inl i))) (by simpa using aux_sym_5952) ?_ ?_)))
    (fun x => Sum.elim (fun p => aux_sym_7789 (σ + 1) (aux_sym_1771 (act x · = 1) p.1) p.2)
      fun i => aux_sym_294 (i < aux_sym_1771 (act x · = 1) (card J))) fun x b => ?_) ?_
  · rintro (j | j) ⟨_ | _, k⟩
    exacts [((ha j).aux_sym_9758 Sum.inl).map fun c => if c = 1 then 0 else _, w _, aux_sym_9419.const _, aux_sym_9419.const _]
  · rintro (j | j) k
    exacts [(aux_sym_6589 j k).aux_sym_9758 Sum.inl, (ho j k).aux_sym_9758 Sum.inl]
  swap
  · simp only [B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    generalize card J = m, card Kv = k
    have a1 : (m + n) * (k + σ + 1) * 1 ≤ (m + n) * (k + σ + 1) * (σ + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 : (m + n) * (2 * (σ + 1) + k + 1) * (σ + 1) ^ 2 ≤ (m + n) * (3 * (k + σ + 1)) * (σ + 1) ^ 2 := by
      gcongr; omega
    nlinarith [Nat.zero_le (m * k), Nat.zero_le (n * k), Nat.zero_le (m * σ), Nat.le_mul_of_pos_left σ hn]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (⟨t, k⟩ | i)
    · exact congrFun (aux_injective_lem_145 ((h.1 t).trans (hlt _ (hc _ _)).symm)) k
    · have := h.2 i
      rw [h.1, hlt _ (by omega)] at this
      exact aux_iff_lem_858.2 this
  · rintro rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun t => hlt (aux_sym_1771 (act x · = 1) t) (hc _ _), fun i => ?_⟩
    rw [hlt _ (hc _ _), hlt _ (by omega), ← aux_iff_lem_858]; rfl
  rintro rfl
  have aux_sym_6589 : ∀ a ≤ card J + n, ∀ b ≤ card J + n, (∀ k, aux_sym_7789 (σ + 1) a k = aux_sym_7789 (σ + 1) b k) → a = b :=
    fun a h b h' H => by rw [← hlt a h, funext H, hlt b h']
  have h0 : ∀ j, ¬ ∀ k, aux_sym_7789 (σ + 1) (e j + 1) k = 0 := fun j H => by
    have := hlt (e j + 1) (by omega)
    rw [funext H] at this; simp [aux_sym_4844] at this
  have hr : ∀ j, aux_sym_1771 (act x · = 1) (e j) = aux_sym_332 (act x · = 1) j := fun j => rfl
  have hr' : ∀ j, aux_sym_332 (act x · = 1) j ≤ card J + n := fun j => hr j ▸ hc _ _
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Bool × _), Prod.forall,
    Bool.forall_bool, cond, Fin.val_castSucc, hr, ne_eq, aux_iff_lem_858.1 rfl]
  refine ⟨fun h i => ?_, fun h => ⟨fun i k hi => ?_, ?_⟩⟩
  · by_cases hi : i < aux_sym_1771 (act x · = 1) (card J)
    · obtain ⟨j, h1, h2⟩ := aux_eq_lem_9502 (S := (act x · = 1)) (hi.trans_eq (card_eq_lem_85 _))
      rw [← h2, aux_eq_lem_5703 (S := (act x · = 1)) h1]
      exact ((h.2.1 j).2 i (by simp [h1, h2])).symm
    · rw [aux_eq_zero_lem_2060 ((card_eq_lem_85 _).ge.trans (not_lt.1 hi))]; exact funext fun k => h.1 i k hi
  · rw [h, aux_eq_zero_lem_2060 ((card_eq_lem_85 _).ge.trans (not_lt.1 hi))]; rfl
  have k : ∀ j (i : Fin n), (∀ k, (if act x j = 1 then 0 else aux_sym_7789 (σ + 1) (e j + 1) k) = 0) →
      (∀ k, aux_sym_7789 (σ + 1) (aux_sym_332 (act x · = 1) j) k = aux_sym_7789 (σ + 1) i k) → val x j = out x i := fun j i a b => by
    by_cases hj : act x j = 1
    · rw [h, ← aux_sym_6589 _ (hr' _) _ (by omega) b, aux_eq_lem_5703 (S := (act x · = 1)) hj]
    · exact absurd (by simpa [hj] using a) (h0 j)
  refine ⟨fun j => ⟨fun j' H => congrArg (val x) (?_ : j = j'), fun i H => k j i H.1 H.2⟩, fun i =>
    ⟨fun j H => (k j i (fun k => (H.1 k).symm) fun k => (H.2 k).symm).symm,
      fun i' H => congrArg _ (Fin.ext (aux_sym_6589 _ (by omega) _ (by omega) H.2))⟩⟩
  by_cases a : act x j = 1 <;> by_cases a' : act x j' = 1 <;> simp only [a, a', if_true, if_false] at H
  · exact aux_sym_2180 (S := (act x · = 1)) a a' (aux_sym_6589 _ (hr' _) _ (hr' _) H.2)
  · exact absurd (fun k => (H.1 k).symm) (h0 _)
  · exact absurd H.1 (h0 _)
  · exact e.injective (Fin.ext (by have := aux_sym_6589 _ (by omega) _ (by omega) H.1; omega))

lemma sum_eq_lem_9 {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → aux_sym_7418) :
    ∑ u : J → V, aux_sym_294 ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) * G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose s hs using h
  refine (Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j)) (fun a b e => funext fun i => by
    simpa [hs] using congrFun e (s i)) _ _ (fun u hu => ?_) fun a => ?_).symm
  · by_contra aux_sym_8036
    have := aux_lem_23864 (left_ne_zero_of_mul aux_sym_8036)
    refine hu ⟨fun a => u (s a), funext fun j => ?_⟩
    dsimp only
    rcases e : nm j with i | a
    exacts [(this.2 j i e).symm, this.1 _ _ (by rw [hs, e])]
  · rw [aux_eq_lem_4920 (iff_true_intro ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩)]; simp

private lemma card_sum_le_lem_13 {ι : Type} {s : ℕ} {Φ : (ι → F) → aux_sym_7418} (h : auxDef_9346 s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A) (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : aux_sym_7418) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (.inl t), fun c => (rel c).elim id fun k => k.1.elim, h1, h2,
    fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | k
  exacts [rfl, k.1.elim]

private lemma card_option_le_lem_2 {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → aux_sym_7418} (h : auxDef_9346 s Φ) (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A) (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : aux_sym_7418) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := card_sum_le_lem_13 h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let d := Function.invFun f
  have hd : ∀ c, d (f c) = c := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun j => j.2.elim (.inr (Function.invFun e j.1)) fun t =>
    (d j.1).elim (.inr (.inr ())) fun c => (arg c t).map id .inl,
    fun c v => if c ∈ Set.range f then (d c).elim (if v 0 = 0 then 1 else 0) (rel · v) else 1, by simpa,
    fun a => ⟨(e a, none), congrArg _ (Function.leftInverse_invFun e.injective a)⟩, fun x => ?_⟩
  rw [h3, sum_eq_lem_922]
  refine sum_congr rfl fun a _ => ?_
  refine (sum_eq_lem_921 (0 : Unit → F) fun _ => _).symm.trans (sum_congr rfl fun u _ => ?_)
  rw [← Fintype.prod_of_injective f f.injective _ _ (fun c hc => by simp only [hc, ite_false, SignType.coe_one])
    fun c => rfl, Fintype.prod_option]
  simp only [Set.mem_range_self, ite_true, hd, Option.elim, Sum.elim_inr, funext_iff, Unique.forall_iff]
  refine congrArg₂ _ (by by_cases q : u () = 0 <;> simp [q])
    (prod_congr rfl fun c _ => congrArg _ (congrArg _ (funext fun t => ?_)))
  cases arg c t <;> rfl

theorem aux_lem_10692 : AuxNs93 := fun P _ T s σ hσ hK => by
  let S := Fin (s + 1) × Option (Fin 3)
  let D := Fin T ⊕ Fin (s + 1) × (Fin 3 → F) × SignType ⊕ (S ⊕ P) × Fin (σ + T)
  have cS : card S = (s + 1) * 4 := by simp [S]
  have aux_sym_10146 : card SignType = 3 := rfl
  obtain ⟨Θ, h1, h2⟩ := aux_lem_17455 ((D ⊕ P) ⊕ S) (S ⊕ P) (Fin (σ + T)) Unit (σ + 2) T (fun i => .inl (.inl (.inl i)))
    (fun x j k => x (.inl (.inl (.inr (.inr (j, k)))))) (fun x j _ => x (j.elim .inr fun p => .inl (.inr p)))
    (by rw [Fintype.card_sum, cS, pow_add]; omega) (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ _ => aux_sym_9419.aux_sym_353 _
  refine ⟨D, inferInstance, _, ?_, aux_sym_8938.mono (sum_lem_71 (aux_lem_7235 h1 (aux_sym_8938.loc (card_prod_lem_3 fun c : Fin (s + 1) =>
    card_prod_lem_3 fun v : (Fin 3 → F) × SignType => aux_eq_lem_16224 (.aux_sym_353 (.inl (.inl (.inr (.inl (c, v))))))
      (Sum.elim (fun t => .inr (c, some t)) fun _ => .inr (c, none))
      (.inl fun y => if y = v.1 then v.2 else 1))))) ?_, fun Φ h => ?_⟩
  · simp [D, cS, aux_sym_10146]
    nlinarith [Nat.zero_le (s * σ), Nat.zero_le (s * T), Nat.zero_le (card P * σ), Nat.zero_le (card P * T),
      Nat.mul_le_mul_left (s + 1) hK]
  · simp only [Fintype.card_sum, cS, aux_sym_10146, Fintype.card_fin, Fintype.card_unit, Fintype.card_fun, ZMod.card,
      Fintype.card_prod]
    have a1 : ((s + 1) * 4 + card P) * (σ + T + 1 + 1) * (σ + 2 + T + 1) ^ 2 ≤
      (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by gcongr ?_ * ?_ * ?_ ^ 2 <;> omega
    have a2 : (s + card P + 1) * 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (card P)]
  have hT : 0 < 2 ^ T := by positivity
  obtain ⟨A, _, nm, rel, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := card_option_le_lem_2 (S := zmodDef T × Fin (s + 1)) h (by simp; nlinarith)
  clear h
  obtain ⟨cd⟩ : Nonempty ((zmodDef T × P) ⊕ A ↪ zmodDef (σ + T)) := Function.Embedding.nonempty_of_card_le (by
    simp [pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ T) (by omega : s + card P + 1 ≤ 2 ^ σ)])
  refine ⟨fun g => Sum.elim g (Sum.elim (fun p => aux_sym_294 (rel (g, p.1) p.2.1 = p.2.2)) fun p =>
    cd (p.1.elim (fun j => nm ((g, j.1), j.2)) fun q => .inl (g, q)) p.2), fun x => ?_⟩
  rw [aux_sym_3657, ← sum_eq_lem_9 nm aux_sym_5555 _ fun u => ∏ c, ((rel c fun t => u (c, t) : SignType) : aux_sym_7418)]
  refine Fintype.sum_equiv ⟨fun u j => u j.1.1 (j.1.2, j.2), fun u g j => u ((g, j.1), j.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun u => ?_
  rw [h2 _ fun _ _ => rfl, Fintype.prod_prod_type]
  refine congrArg₂ _ (aux_eq_lem_4920 ?_) (prod_congr rfl fun g _ => prod_congr rfl fun c _ => by
    simp [Fintype.prod_prod_type, aux_iff_lem_858.1 rfl, aux_sym_1505.ev, apply_ite (SignType.cast : SignType → aux_sym_7418)])
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Unit), forall_const, Equiv.coe_fn_mk]
  simp only [cd.injective.eq_iff, S, Prod.forall, Sum.inl.injEq, Prod.mk.injEq]
  grind
theorem aux_lem_18076 : auxDef_11876 := aux_lem_14572
theorem aux_lem_30474 : cardDef_51 := aux_lem_16536
theorem aux_lem_24055 : AuxNs118 := aux_lem_776
theorem aux_lem_26045 : AuxNs93 := aux_lem_10692
theorem aux_sym_267 : CardSumProdStruct := aux_sym_8938

end
end aux_sym_4249.AuxNs385
