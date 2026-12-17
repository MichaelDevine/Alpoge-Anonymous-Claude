module

public import Proofs.Finset.FinsetCardOption34

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma AuxNs62.aux_decl_377 {p : AuxStruct66} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → aux_sym_7418}
    {aux_sym_5829 : R → Option (ℕ × Bool)} {V : (R → F) → X → aux_sym_7418} (H : AuxNs62 p k f aux_sym_5829 V) (e : X' ≃ X) :
    AuxNs62 p k (fun x => f (e x)) aux_sym_5829 fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => aux_sym_2804 p.aux_sym_2504.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace FinsetCardNs6
variable {aux_sym_5128 aux_sym_3127 S aux_sym_3296 aux_sym_6157 : Type} {l : ℕ}

abbrev AuxNs5020 (S aux_sym_5128 : Type) (l : ℕ) := Bool × S × zmodDef l ⊕ aux_sym_5128 × zmodDef l

def name (nm : S → Option (aux_sym_5128 ⊕ aux_sym_3127)) : AuxNs5020 S aux_sym_5128 l → Option (aux_sym_5128 ⊕ aux_sym_3127) × zmodDef l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def aux_sym_30 (v : S → aux_sym_7815 l) (x : aux_sym_5128 → aux_sym_7815 l) : AuxNs5020 S aux_sym_5128 l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def AuxNs288 (nm : S → Option (aux_sym_5128 ⊕ aux_sym_3127)) (v : S → aux_sym_7815 l) (x : aux_sym_5128 → aux_sym_7815 l) : Prop :=
  ∀ a b : AuxNs5020 S aux_sym_5128 l, name nm a = name nm b → aux_sym_30 v x a = aux_sym_30 v x b

lemma of_option_lem_31 (nm : S → Option (aux_sym_5128 ⊕ aux_sym_3127)) (x : aux_sym_5128 → aux_sym_7815 l) (y : aux_sym_3127 → aux_sym_7815 l) :
    AuxNs288 nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : AuxNs5020 S aux_sym_5128 l, aux_sym_30 (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma AuxNs288.aux_sym_84 {nm : S → Option (aux_sym_5128 ⊕ aux_sym_3127)} {v : S → aux_sym_7815 l} {x : aux_sym_5128 → aux_sym_7815 l} (h : AuxNs288 nm v x) :
    ∃ y : aux_sym_3127 → aux_sym_7815 l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def aux_sym_293 (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F) (n : Option (aux_sym_5128 ⊕ aux_sym_3127) × zmodDef l) :
    (aux_sym_3296 ⊕ aux_sym_6157) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (aux_sym_9065 (n.1.bind Sum.getLeft?)) (aux_sym_4323 (n.1.bind Sum.getRight?))) n.2

lemma aux_lem_21362 (aux_sym_9065 : Option aux_sym_5128 ↪ (aux_sym_3296 → F)) (aux_sym_4323 : Option aux_sym_3127 ↪ (aux_sym_6157 → F)) :
    (aux_sym_293 (l := l) aux_sym_9065 aux_sym_4323).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := aux_sym_9065.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := aux_sym_4323.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {aux_sym_2924 aux_sym_899 aux_sym_9112 : Type}

def optionDef_77 (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (s : aux_sym_2924 × aux_sym_9112) : Option (aux_sym_5128 ⊕ aux_sym_3127) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma iff_of_option_lem_11 {tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)} {t : aux_sym_3127} :
    (∀ s, optionDef_77 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [optionDef_77, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [optionDef_77, hs] at e
  exact h b j s (e ▸ hs)

lemma eq_of_option_lem_59 (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (x : aux_sym_5128 → aux_sym_7815 l) (y : aux_sym_3127 → aux_sym_7815 l) (j : aux_sym_2924) (s : aux_sym_9112) :
    (optionDef_77 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold optionDef_77
  rcases tg j s with _ | _ | _ <;> rfl

def aux_sym_69 (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) (s : aux_sym_2924 × aux_sym_9112) : aux_sym_7815 l := fun p => w (s.1, .inr (s.2, p))

def AuxNs2319 (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (x : aux_sym_5128 → aux_sym_7815 l)
    (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) : Prop :=
  (∀ k : aux_sym_2924 × aux_sym_899, w (k.1, .inl k.2) = aux_sym_2767 k.1 k.2) ∧ AuxNs288 (optionDef_77 tg) (aux_sym_69 w) x

lemma sum_prod_eq_of_option_lem [Fintype aux_sym_3127] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] {E : (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l → F) → aux_sym_7418}
    {aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F} {tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)} {v : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418} (h : optionSumProdDef_2 E aux_sym_2767 tg v)
    (x : aux_sym_5128 → aux_sym_7815 l) : v x = ∑ w, aux_sym_294 (AuxNs2319 aux_sym_2767 tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← iff_of_option_lem_11, ← eq_of_option_lem_59]
  refine sum_eq_lem_328 (fun y k => Sum.elim (aux_sym_2767 k.1) (fun p => (optionDef_77 tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, of_option_lem_31 _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, optionDef_77 tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, aux_sym_6589⟩ := hw.2.aux_sym_84
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (aux_sym_6589 (j, s)) p).symm]

abbrev auxDef_9843 (aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 : Type) := aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × (aux_sym_3296 ⊕ aux_sym_6157 ⊕ Unit))

def aux_sym_40 (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (c : auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 → F) : AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l → (aux_sym_3296 ⊕ aux_sym_6157) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (aux_sym_9065 (some a.1)) 0) a.2

lemma eq_of_option_lem_70 {aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F} {aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F} (h0 : aux_sym_9065 none = 0) (h_step_51736 : aux_sym_4323 none = 0)
    (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (a : AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) :
    aux_sym_40 aux_sym_9065 (optionDef_29 aux_sym_9065 aux_sym_4323 aux_sym_2767 tg) a = aux_sym_293 aux_sym_9065 aux_sym_4323 (name (optionDef_77 tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [aux_sym_40, aux_sym_293, name, optionDef_77, optionDef_29, h0, h_step_51736]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def AuxNs4019 (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (c : auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 → F) (x : aux_sym_5128 → aux_sym_7815 l)
    (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) : Prop :=
  (∀ k : aux_sym_2924 × aux_sym_899, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l, aux_sym_40 aux_sym_9065 c a = aux_sym_40 aux_sym_9065 c b → aux_sym_30 (aux_sym_69 w) x a = aux_sym_30 (aux_sym_69 w) x b

lemma iff_of_option_lem_6 {aux_sym_9065 : Option aux_sym_5128 ↪ (aux_sym_3296 → F)} {aux_sym_4323 : Option aux_sym_3127 ↪ (aux_sym_6157 → F)} (h0 : aux_sym_9065 none = 0) (h_step_51736 : aux_sym_4323 none = 0)
    (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (x : aux_sym_5128 → aux_sym_7815 l)
    (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) : AuxNs4019 aux_sym_9065 (optionDef_29 aux_sym_9065 aux_sym_4323 aux_sym_2767 tg) x w ↔ AuxNs2319 aux_sym_2767 tg x w := by
  simp only [AuxNs4019, eq_of_option_lem_70 h0 h_step_51736, (aux_lem_21362 aux_sym_9065 aux_sym_4323).eq_iff]
  rfl

lemma card_of_option_lem_3 [Fintype aux_sym_5128] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] [Fintype aux_sym_3296] [Fintype aux_sym_6157] {ι : Type} {σ : ℕ}
    (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (rc : auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 → ι) (aux_sym_10513 : aux_sym_5128 × zmodDef l → ι)
    (rw : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → ι) (hσ : card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) ≤ 2 ^ σ) :
    auxDef_9346 (card (aux_sym_2924 × aux_sym_899) + 1000 * card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) * (card aux_sym_3296 + card aux_sym_6157 + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => aux_sym_294 (AuxNs4019 aux_sym_9065 (fun k => z (rc k)) (fun o p => z (aux_sym_10513 (o, p))) fun k => z (rw k)) := by
  let := Val.aux_sym_209
  have cons := aux_lem_30474 ι (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) ((aux_sym_3296 ⊕ aux_sym_6157) ⊕ Fin l) Unit σ (fun z => aux_sym_40 aux_sym_9065 fun k => z (rc k))
    (fun z a _ => aux_sym_30 (aux_sym_69 fun k => z (rw k)) (fun o p => z (aux_sym_10513 (o, p))) a) hσ ?_ ?_
  · refine aux_lem_33111 (aux_lem_18852 (aux_lem_26413 (card_lem_107 fun k : aux_sym_2924 × aux_sym_899 => aux_sym_8141 (aux_sym_9419.aux_sym_353 (rw (k.1, .inl k.2)))
      (aux_sym_9419.aux_sym_353 (rc (k.1, .inl k.2))) (aux_sym_9419.aux_sym_353 (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => aux_eq_lem_4920 ?_
    simp only [AuxNs4019, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [aux_sym_9419.const _, aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _, aux_sym_9419.const _]
    · have : Nonempty ι := ⟨aux_sym_10513 (o, p)⟩
      exact aux_sym_9419.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _]
    · exact aux_sym_9419.aux_sym_353 _

lemma card_le_lem_61 [Fintype aux_sym_5128] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] :
    card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) ≤ 2 * (card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card (aux_sym_5128 × zmodDef l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma card_le_lem_360 [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] (Λ : ℕ) :
    card (auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 (Fin Λ) (Fin Λ)) ≤ card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) * (2 * Λ + 1) := by
  have hS : card aux_sym_9112 ≤ card aux_sym_9112 * card (zmodDef l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma aux_lem_23 [Fintype aux_sym_5128] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] (Λ : ℕ) :
    card (auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 (Fin Λ) (Fin Λ)) + (card (aux_sym_2924 × aux_sym_899) +
      1000 * card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card (aux_sym_5128 × zmodDef l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card (aux_sym_5128 × zmodDef l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have aux_sym_1236 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (card_le_lem_360 (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (aux_sym_2924 × aux_sym_899) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := card_le_lem_61 (aux_sym_5128 := aux_sym_5128) (aux_sym_2924 := aux_sym_2924) (aux_sym_899 := aux_sym_899) (aux_sym_9112 := aux_sym_9112) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma aux_sym_10171 [Fintype aux_sym_5128] [Fintype aux_sym_3127] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] {R X : Type} {Λ s : ℕ}
    (e : X ≃ aux_sym_5128 × zmodDef l) {aux_sym_9065 : Option aux_sym_5128 ↪ (Fin Λ → F)} {aux_sym_4323 : Option aux_sym_3127 ↪ (Fin Λ → F)} (h0 : aux_sym_9065 none = 0)
    (h_step_51736 : aux_sym_4323 none = 0) {aux_sym_2767 : (R → F) → aux_sym_2924 → aux_sym_899 → F} {tg : (R → F) → aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
    (hF : aux_sym_6047 s fun κ => optionDef_29 aux_sym_9065 aux_sym_4323 (aux_sym_2767 κ) (tg κ)) (hΛ : card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) ≤ 2 ^ Λ) :
    auxDef_9346 (s + 10 ^ 6 * (card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card (aux_sym_5128 × zmodDef l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F => aux_sym_294 (AuxNs2319 (aux_sym_2767 fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.aux_sym_209
  have key := aux_sym_6047.use (hF.aux_sym_9758 (R := (R ⊕ X) ⊕ aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l)) fun r => .inl (.inl r))
    (card_of_option_lem_3 aux_sym_9065 .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine aux_lem_33111 (aux_lem_18852 key ?_) fun z => aux_eq_lem_4920 (iff_of_option_lem_6 h0 h_step_51736 ..).symm
  have := aux_lem_23 (aux_sym_5128 := aux_sym_5128) (aux_sym_2924 := aux_sym_2924) (aux_sym_899 := aux_sym_899) (aux_sym_9112 := aux_sym_9112) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end FinsetCardNs6
end
end aux_sym_4249.AuxNs385
