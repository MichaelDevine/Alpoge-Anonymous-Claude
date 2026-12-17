module

public import Proofs.Finset.FinsetCardOption65

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_9762
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {J : Type} [Fintype J] {b : ℕ}

def cardOptionDef_3 (c : ℕ) : Prop := ∀ (J aux_sym_5781 Kv : Type) [Fintype J] [Fintype aux_sym_5781] [Fintype Kv] (q : ℕ), 0 < q →
  ∃ μ : (Bool × J × Option aux_sym_5781 → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ : aux_sym_5781 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    aux_sym_5976 (c * q ^ 2 * card J * (card aux_sym_5781 + card Kv + 1)) fun x : Bool × J × Option aux_sym_5781 ⊕ J ⊕ Bool × J × Kv → F =>
      aux_sym_294 ((∀ a, x (.inr (.inl a)) = aux_sym_294 (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = aux_sym_864 (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))

def aux_sym_47 (γ : Fin b → F) (t : Option (Fin b)) : F := t.elim 1 γ

lemma iff_of_option_lem_8 {r : Option (Fin b) → F} {γ : Fin b → F} : r = aux_sym_47 γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, aux_sym_47]

def aux_decl_458 (p : J → Prop) : ℕ := #{a | p a}
lemma aux_eq_lem_14946 (p : J → Prop) [DecidablePred p] : #{a | p a} = aux_decl_458 p := by unfold aux_decl_458; congr

lemma le_of_option_lem_16 {R : Type} (c k : J → R) (μ : J → Option J) (hμ : ∀ a s, μ a = some s → c a = k s) (r : R) :
    aux_decl_458 (fun a => c a = r ∧ μ a = none) + aux_decl_458 (k · = r) ≤ aux_decl_458 (c · = r) + aux_decl_458 fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r} : Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r} : Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3 : #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, aux_eq_lem_14946] at h1 h2 h3
  omega

lemma aux_le_lem_5749 {B q m : ℕ} (S : J → Prop) (key : J → Fin b → F) (h1 : ∀ a, S a → aux_sym_8261 (key a) < B)
    (h2 : ∀ γ, aux_sym_8261 γ < B → q * aux_decl_458 (fun a => S a ∧ key a = γ) ≤ m) : q * aux_decl_458 S ≤ B * m := by
  rw [aux_decl_458, card_eq_sum_card_fiberwise (f := key) (t := {γ | aux_sym_8261 γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, aux_eq_lem_14946]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn aux_sym_8261 (fun γ hγ => by simpa using hγ) aux_injective_lem_145.injOn).trans (card_range B).le

lemma log_lem_11 {N B q : ℕ} (hq : 0 < q) (hB : 0 < B) (hN : q ≤ N) : ∃ a ≤ N, N ≤ 2 ^ (Nat.log 2 q + 1) * a ∧
    q * a ≤ 3 * (B * N) ∧ ∀ n ≤ N, q * n ≤ B * (2 * N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B * (2 * N)) q
  have h3 := Nat.lt_mul_div_succ (B * (2 * N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B * (2 * N) / q + 1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B * (2 * N) / q + 1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B * (2 * N) / q + 1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)

structure AuxNs3684 {J' : Type} (k c : J → Option (Fin b) → F) (φ : J → Option (J ⊕ J')) : Prop where
  inj : AuxNs2813 φ
  total : ∀ a, c a none = 1 → φ a ≠ none
  key : ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1

def cardOptionDef (B q : ℕ) (k c : J → Option (Fin b) → F) : Prop := (∀ a, c a none = 1 → aux_sym_8261 (fun t => c a (some t)) < B) ∧
  ∀ γ, aux_sym_8261 γ < B → q * aux_decl_458 (c · = aux_sym_47 γ) ≤ q * aux_decl_458 (k · = aux_sym_47 γ) + card J

def AuxNs5523 {J' : Type} (Kv : Type) (s : ℕ) (aux_sym_8606 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')) : Prop :=
  aux_sym_5976 s fun x : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    aux_sym_294 (aux_sym_8606 (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      aux_sym_192 (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)

def aux_decl_866 {J' : Type} (μ : J → Option J) (l : J → F) (ν : J → J') (a : J) : Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)

section
variable {J' : Type} {μ : J → Option J} {l : J → F} {ν : J → J'} {a : J}
lemma aux_iff_lem_137 {s : J} : aux_decl_866 μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold aux_decl_866
  cases μ a <;> simp
lemma aux_iff_lem_608 (h : l a = 1 → μ a = none) {j : J'} : aux_decl_866 μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold aux_decl_866
  cases e : μ a <;> simp_all
lemma aux_eq_lem_6052 (v : J → F) (s : J) : aux_sym_192 (aux_decl_866 μ l ν) v (.inl s) = aux_sym_192 μ v s := eq_of_option_lem_66 fun _ => aux_iff_lem_137
lemma sum_eq_lem_64 (h : ∀ a, l a = 1 → μ a = none) (v : J → F) (j : J') :
    aux_sym_192 (aux_decl_866 μ l ν) v (.inr j) = ∑ a, aux_sym_294 (l a = 1 ∧ ν a = j) * v a := by
  simp only [aux_eq_lem_7200, aux_iff_lem_608 (h _)]
end

theorem aux_sym_8607 {c₁ : ℕ} (hM : cardOptionDef_3 c₁) : ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (b B q T w : ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2 ^ T → card Kv + b + T + 1 ≤ w →
    ∃ (J' : Type) (_ : Fintype J') (aux_sym_8606 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * card J ∧ card J' ≤ c * q * card J ∧
      (∀ k c, cardOptionDef B q k c → aux_sym_8606 k c) ∧ (∀ k c, aux_sym_8606 k c → AuxNs3684 k c (φ k c)) ∧
      AuxNs5523 Kv (c * q ^ 2 * card J * w) aux_sym_8606 φ := by
  obtain ⟨c₂, hC⟩ := aux_sym_281
  refine ⟨2 * c₁ + 20 * c₂ + 4, fun J Kv _ _ b B q T w hq hB h_step_43330 aux_sym_5952 hw => ?_⟩
  obtain ⟨μ, μ1, μ2, h_step_31155, h_step_21144⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, aux_sym_6438⟩ := log_lem_11 hq hB h_step_43330
  obtain ⟨J', _, ν, aux_sym_5277, h_step_53381, h_step_55506⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans aux_sym_5952)
  have hl : Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c : J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c : J → Option (Fin b) → F) (a : J) => (aux_sym_294 (c a none = 1 ∧ μ' k c a = none) : F)
  have h_step_2030 : ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have aux_sym_2961 : ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (aux_sym_9302.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => aux_decl_866 (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => h_step_2030 _ _ _ _ (aux_iff_lem_137.1 e)⟩, ?_⟩
  · calc q * card J' ≤ q * (c₂ * (Nat.log 2 q + 1 + 1) * a) := by gcongr
      _ = c₂ * (Nat.log 2 q + 1 + 1) * (q * a) := by ring
      _ ≤ c₂ * (2 * (Nat.log 2 q + 1)) * (3 * (B * card J)) := by gcongr; omega
      _ = 6 * c₂ * (Nat.log 2 q + 1) * B * card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂ * (2 * q) * card J := aux_sym_5277.trans (by gcongr; omega)
      _ = 2 * c₂ * q * card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine aux_sym_6438 _ (card_le_univ _) ?_
    rw [wt, aux_eq_lem_14946]
    refine aux_le_lem_5749 _ (fun a t => c a (some t)) (fun a e => h1 a (aux_sym_9302.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (le_of_option_lem_16 c k (μ' k c) (fun a s e => (h_step_2030 _ _ _ _ e).1) (aux_sym_47 γ))
    have e2 := h2 γ hγ
    have aux_sym_7858 := h_step_31155 (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [aux_eq_lem_14946, Bool.cond_true, Bool.cond_false, ← and_assoc, ← iff_of_option_lem_8] at aux_sym_7858
    have aux_sym_755 : (fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = aux_sym_47 γ ∧ μ' k c a = none := by
      ext a; simp only [l, aux_sym_9302, iff_of_option_lem_8, funext_iff (g := γ)]; tauto
    rw [aux_sym_755]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (aux_iff_lem_137.1 e) (aux_iff_lem_137.1 e')
    · obtain ⟨e1, e2⟩ := (aux_iff_lem_608 (aux_sym_2961 k c a)).1 e
      obtain ⟨aux_sym_7858, aux_sym_755⟩ := (aux_iff_lem_608 (aux_sym_2961 k c a')).1 e'
      exact h_step_53381 _ h e1 aux_sym_7858 (e2.trans aux_sym_755.symm)
  · unfold aux_decl_866
    cases e' : μ' k c a <;> simp [l, e, e']
  have n1 := h_step_21144.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => aux_sym_9419.aux_sym_353 _
  have aux_sym_6544 := h_step_55506.comp (g := fun (y : ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => aux_sym_9419.aux_sym_353 _
  have aux_sym_1186 := card_lem_107 (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a : J =>
    aux_sym_8141 (aux_sym_9419.aux_sym_353 (.inr (true, a))) (aux_sym_9419.aux_sym_353 (.inl (.inl (.inl a, .inl none)))) (aux_sym_9419.aux_sym_353 (.inr (false, a)))
      fun u v m => u = aux_sym_294 (v = 1 ∧ m ≠ 1)
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 n1 (aux_lem_26413 aux_sym_1186 aux_sym_6544)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (aux_sym_294 (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e : (fun p : Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), aux_eq_lem_6052, sum_eq_lem_64 (aux_sym_2961 _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = aux_sym_294 (μ' k c a ≠ none)) ∧ ∀ s v, _ = aux_sym_192 (μ' k c) _ s) ∧
      (∀ a, u (true, a) = aux_sym_294 (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, aux_sym_7858, aux_sym_755⟩
      have aux_sym_6595 : (fun a => u (true, a)) = l k c := funext fun a => by
        rw [aux_sym_7858, e1]; simp only [l, ne_eq, aux_sym_9302, not_not]
      simp only [congrFun aux_sym_6595] at aux_sym_755
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun aux_sym_6595 a), aux_sym_755.1, e2, aux_sym_755.2⟩
    · rintro ⟨rfl, e1, e2, aux_sym_7858⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, aux_sym_9302, not_not],
        e1, aux_sym_7858⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1 : 2 ^ (Nat.log 2 q + 1) ≤ 2 * q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2 : Nat.log 2 q ≤ T := (Nat.log_mono_right (h_step_43330.trans aux_sym_5952)).trans_eq (Nat.log_pow one_lt_two T)
    have h3 : card J * 1 ≤ card J * (q ^ 2 * w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4 : c₁ * q ^ 2 * card J * (b + (b + 1 + card Kv) + 1) ≤ c₁ * q ^ 2 * card J * (2 * w) := by gcongr; omega
    have h5 : c₂ * (Nat.log 2 q + 1 + 1) * (2 ^ (Nat.log 2 q + 1) * a) * (b + 1 + card Kv + T + (Nat.log 2 q + 1) + 1) ≤
        c₂ * (2 * q) * (2 * q * card J) * (3 * w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂ * q ^ 2 * card J * w)]

end
end aux_sym_4249.AuxNs385.aux_sym_9762
