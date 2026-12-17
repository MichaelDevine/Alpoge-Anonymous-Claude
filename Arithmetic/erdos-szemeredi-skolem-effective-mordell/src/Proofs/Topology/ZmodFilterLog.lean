module

public import Proofs.ZMod.ZmodFinsetCardEq4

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
variable {ι κ : Type} {s s' : ℕ}

lemma card_lem_110 {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, aux_sym_9419 (g · k)) (Φ : (K → F) → aux_sym_7418)
    (hΦ : ∀ x, AuxNs5954 (Φ x) := by h_step_20072) : aux_sym_5976 (8 * 2 ^ card K) fun x => Φ (g x) := (card_lem_50 K Φ hΦ).comp hg
lemma card_eq_lem_35 {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, aux_sym_9419 (f · k)) (hg : ∀ k, aux_sym_9419 (g · k)) :
    aux_sym_5976 (card K) fun x => aux_sym_294 (f x = g x) :=
  (card_lem_107 fun k => aux_sym_8141 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma aux_eq_lem_16202 {n} (c : Fin (n + 1) → F) : aux_sym_8261 c = (c 0).val + 2 * aux_sym_8261 fun i => c i.succ := by
  simp only [aux_sym_4844, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma aux_sym_4108 {n k} {a : Fin n → F} (h : aux_sym_8261 a = k) : a = aux_sym_7789 n k :=
  aux_injective_lem_145 (by rw [aux_sym_845 (h ▸ aux_lt_lem_699 a), h])

lemma aux_eq_lem_5817 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, aux_sym_9419 (a · i)) → (∀ i, aux_sym_9419 (b · i)) → (∀ i, aux_sym_9419 (c · i)) → aux_sym_9419 ci →
    aux_sym_5976 (257 * n + 1) fun x => aux_sym_294 (aux_sym_8261 (c x) = aux_sym_8261 (a x) + aux_sym_8261 (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => aux_lem_33111 (aux_sym_8141 hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [aux_sym_4844]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : aux_sym_9419 fun x : ι ⊕ Unit → F => x (.inr ()) := aux_sym_9419.aux_sym_353 _
    refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_lem_110 (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).aux_sym_9758 Sum.inl, (hb 0).aux_sym_9758 Sum.inl, (hc 0).aux_sym_9758 Sum.inl, hi.aux_sym_9758 Sum.inl, v])
      fun w => aux_sym_294 ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).aux_sym_9758 Sum.inl)
        (fun i => (hb _).aux_sym_9758 Sum.inl) (fun i => (hc _).aux_sym_9758 Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, aux_eq_lem_16202 (a x), aux_eq_lem_16202 (b x), aux_eq_lem_16202 (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (aux_sym_8261 fun i => a x i.succ) = A, (aux_sym_8261 fun i => b x i.succ) = B, (aux_sym_8261 fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma card_sum_eq_lem_3 [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, aux_sym_9419 (a · j i)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    aux_sym_5976 (300 * (card J + 1) * (w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j, aux_sym_8261 (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, aux_sym_9419 (a · j i)) → (∀ i, aux_sym_9419 (o · i)) →
      aux_sym_5976 (300 * (#S + 1) * (w + 1)) fun x => aux_sym_294 (aux_sym_8261 (o x) = ∑ j ∈ S, aux_sym_8261 (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (aux_eq_lem_5817 w ho ho ho (aux_sym_9419.const 0)).mono (by simp; omega) fun x =>
        aux_eq_lem_4920 (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).aux_sym_9758 Sum.inl) fun i => aux_sym_9419.aux_sym_353 _) (aux_eq_lem_5817 w (fun i => (ha j i).aux_sym_9758 Sum.inl)
        (fun i => aux_sym_9419.aux_sym_353 (.inr i)) (fun i => (ho i).aux_sym_9758 Sum.inl) (aux_sym_9419.const 0)))
        (fun x => aux_sym_7789 w (∑ j ∈ S, aux_sym_8261 (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨aux_sym_4108 h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := aux_lt_lem_699 (o x)
      have e : aux_sym_8261 u = _ := h.1 ▸ aux_sym_845 (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def aux_sym_287 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma aux_eq_lem_14809 {n w} (h : n ≤ w) (a : Fin n → F) : aux_sym_8261 (aux_sym_287 w a) = aux_sym_8261 a := by
  rw [aux_sym_4844, aux_sym_4844, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [aux_sym_287, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [aux_sym_287, this, this.trans_le h]
lemma aux_lem_3365 [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, aux_sym_9419 (a · i)) (i) :
    aux_sym_9419 fun x => aux_sym_287 w (a x) i := aux_sym_9419.aux_lem_459 (fun _ => h _) fun _ => aux_sym_9419.const _

lemma card_lem_81 {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (aux_sym_6589 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : aux_sym_5976 s fun x : ι ⊕ G × Fin w → F => aux_sym_294 (∀ g, aux_sym_8261 (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : aux_sym_5976 s' fun x : ι ⊕ G × Fin w → F => aux_sym_294 (p (fun i => x (.inl i)) fun g => aux_sym_8261 fun i => x (.inr (g, i)))) :
    aux_sym_5976 (card G * w + (s + s')) fun x => aux_sym_294 (p x (v x)) := by
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 h h') (fun x k => aux_sym_7789 w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (aux_sym_4108 (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [aux_sym_845 (aux_sym_6589 ..), implies_true, true_and] using h

lemma card_eq_lem_169 [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, aux_sym_9419 (a · j k)) (ho : ∀ j k, aux_sym_9419 (o · j k))
    (hg : ∀ j k, aux_sym_9419 (g · j k)) : aux_sym_5976 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => aux_sym_294 (∀ j, o x j = g x (a x j)) := by
  refine (aux_lem_30474 ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, aux_sym_9419.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => aux_eq_lem_4920
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma card_le_lem_399 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (act · j))
    (aux_sym_5952 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    aux_sym_5976 (20 * (card J + 1) * (w + 1)) fun x => aux_sym_294 (aux_sym_1771 (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have hc : ∀ (p : J → Prop) t, aux_sym_8261 (aux_sym_7789 (w + 1) (aux_sym_1771 p t)) = aux_sym_1771 p t := fun p t =>
    aux_sym_845 ((card_le_univ _).trans_lt aux_sym_5952)
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_eq_lem_134 (fun j => (ha j).aux_sym_9758 Sum.inl) fun t k => v (t, k))
    (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 (w + 1) (fun k => v (.last _, k)) (fun k => aux_sym_9419.const (aux_sym_7789 (w + 1) n k))
      (aux_sym_9419.const 1) (aux_sym_9419.const 1))) (fun x p => aux_sym_7789 (w + 1) (aux_sym_1771 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, aux_sym_845 hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (aux_injective_lem_145 ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma aux_lem_27554 {ι : Type} {a b c e : (ι → F) → F} (ha : aux_sym_9419 a) (hb : aux_sym_9419 b) (hc : aux_sym_9419 c) (he : aux_sym_9419 e)
    (p : F → F → F → F → Prop) : aux_sym_5976 128 fun x => aux_sym_294 (p (a x) (b x) (c x) (e x)) :=
  card_lem_110 (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => aux_sym_294 (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma aux_eq_lem_9633 (h : ∀ j, S j → v j = v' j) : aux_decl_384 S v = aux_decl_384 S v' := funext fun i => by
  unfold aux_decl_384; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma aux_sym_3300 {K : Type} (v : J → K → F) (i k) : aux_decl_384 S v i k = aux_decl_384 S (v · k) i := by
  unfold aux_decl_384; split_ifs <;> rfl
lemma aux_sym_9302 {p : Prop} : (aux_sym_294 p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma aux_lem_10008 {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma aux_lem_2087 {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    aux_sym_9419 fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := aux_sym_9419.aux_lem_459 (fun _ => .aux_sym_353 _) fun _ => .const _

lemma aux_lem_20625 {D : Type} {Φ : (D ⊕ ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (d : D → F) :
    aux_sym_5976 (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : aux_sym_9419 fun x : ι ⊕ Unit → F => x (.inr ()) := aux_sym_9419.aux_sym_353 _
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((aux_sym_8141 z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_eq_lem_921 (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma aux_le_lem_5087 (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma aux_eq_lem_4352 {Φ Ψ : (ι → F) → aux_sym_7418} {b : (ι → F) → F} (hb : aux_sym_9419 b) (h : aux_sym_5976 s Φ) (h' : aux_sym_5976 s' Ψ) :
    aux_sym_5976 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  aux_lem_33111 ((aux_lem_18076 _ _ _ _ hb h).mul (aux_lem_18076 _ _ _ _ (hb.map fun a => aux_sym_294 (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma aux_eq_lem_10083 (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then aux_sym_294 p else aux_sym_294 q : aux_sym_7418) = aux_sym_294 ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma aux_lem_29348 {A : ℕ} {Φ : (ι → F) → aux_sym_7418} (h : aux_sym_2032 A Φ) (hΦ : ∀ x, AuxNs5954 (Φ x) := by h_step_20072) :
    aux_sym_5976 (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact aux_lem_18852 (aux_lem_33111 (card_lem_110 (K := s) (fun k => .aux_sym_353 k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma sum_eq_zero_lem_33 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → aux_sym_7418) :
    ∑ y, aux_sym_294 (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [aux_sym_7818 fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [aux_sym_1225, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def aux_sym_6360 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma aux_sym_10983 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → aux_sym_7418) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := sum_eq_lem_922 f
lemma aux_sym_5877 (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end aux_sym_4249.AuxNs385
