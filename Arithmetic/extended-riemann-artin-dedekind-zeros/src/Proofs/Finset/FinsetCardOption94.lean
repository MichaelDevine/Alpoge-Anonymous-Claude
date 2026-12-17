module

public import Proofs.Finset.FinsetCardOption84

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma AuxNs62.aux_decl_377 {p : AuxStruct66} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → aux_sym_7418} {aux_sym_5829 : R → Option (ℕ × Bool)} {V : (R → F) → X → aux_sym_7418} (H : AuxNs62 p k f aux_sym_5829 V)
    (e : X' ≃ X) :
    AuxNs62 p k (fun x => f (e x)) aux_sym_5829 fun κ x => V κ (e x) := by
  unfold AuxNs62 at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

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
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, aux_sym_30] <;>
    simp [← h.1]

lemma AuxNs288.aux_sym_84 {nm : S → Option (aux_sym_5128 ⊕ aux_sym_3127)} {v : S → aux_sym_7815 l} {x : aux_sym_5128 → aux_sym_7815 l} (h : AuxNs288 nm v x) :
    ∃ y : aux_sym_3127 → aux_sym_7815 l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def aux_sym_293 (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F) (n : Option (aux_sym_5128 ⊕ aux_sym_3127) × zmodDef l) :
    (aux_sym_3296 ⊕ aux_sym_6157) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (aux_sym_9065 (n.1.bind Sum.getLeft?)) (aux_sym_4323 (n.1.bind Sum.getRight?))) n.2

lemma aux_lem_21362 (aux_sym_9065 : Option aux_sym_5128 ↪ (aux_sym_3296 → F)) (aux_sym_4323 : Option aux_sym_3127 ↪ (aux_sym_6157 → F)) :
    (aux_sym_293 (l := l) aux_sym_9065 aux_sym_4323).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := aux_sym_9065.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := aux_sym_4323.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {aux_sym_2924 aux_sym_899 aux_sym_9112 : Type}

def optionDef_77 (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (s : aux_sym_2924 × aux_sym_9112) : Option (aux_sym_5128 ⊕ aux_sym_3127) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma iff_of_option_lem_11 {tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)} {t : aux_sym_3127} :
    (∀ s, optionDef_77 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [optionDef_77, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [optionDef_77, hj] at e
  exact h b j s (e ▸ hj)

lemma eq_of_option_lem_59 (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (x : aux_sym_5128 → aux_sym_7815 l) (y : aux_sym_3127 → aux_sym_7815 l)
    (j : aux_sym_2924) (s : aux_sym_9112) :
    (optionDef_77 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [optionDef_77]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def aux_sym_69 (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) (s : aux_sym_2924 × aux_sym_9112) : aux_sym_7815 l := fun p => w (s.1, .inr (s.2, p))

def AuxNs2319 (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (x : aux_sym_5128 → aux_sym_7815 l)
    (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) : Prop :=
  (∀ k : aux_sym_2924 × aux_sym_899, w (k.1, .inl k.2) = aux_sym_2767 k.1 k.2) ∧ AuxNs288 (optionDef_77 tg) (aux_sym_69 w) x

lemma sum_prod_eq_of_option_lem [Fintype aux_sym_3127] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112]
    {E : (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l → F) → aux_sym_7418} {aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F} {tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
    {v : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418} (h : optionSumProdDef_2 E aux_sym_2767 tg v) (x : aux_sym_5128 → aux_sym_7815 l) :
    v x = ∑ w, aux_sym_294 (AuxNs2319 aux_sym_2767 tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine sum_eq_lem_328 (fun y k => Sum.elim (aux_sym_2767 k.1)
    (fun p => (tg k.1 p.1).elim 0 (Sum.elim x fun t => y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    convert of_option_lem_31 (optionDef_77 tg) x y using 1
    exact funext fun s => (eq_of_option_lem_59 tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p => by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.aux_sym_84
    refine ⟨y, fun t ht => hy0 t (iff_of_option_lem_11.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [eq_of_option_lem_59] at e
      exact e.symm

abbrev auxDef_9843 (aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 : Type) := aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × (aux_sym_3296 ⊕ aux_sym_6157 ⊕ Unit))

def aux_sym_40 (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (c : auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 → F) :
    AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l → (aux_sym_3296 ⊕ aux_sym_6157) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (aux_sym_9065 (some a.1)) 0) a.2

lemma eq_of_option_lem_70 {aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F} {aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F} (h0 : aux_sym_9065 none = 0)
    (h_step_51736 : aux_sym_4323 none = 0) (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool))
    (a : AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) :
    aux_sym_40 aux_sym_9065 (optionDef_29 aux_sym_9065 aux_sym_4323 aux_sym_2767 tg) a = aux_sym_293 aux_sym_9065 aux_sym_4323 (name (optionDef_77 tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [aux_sym_40, optionDef_29, aux_sym_293, name, optionDef_77, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def AuxNs4019 (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (c : auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 → F) (x : aux_sym_5128 → aux_sym_7815 l)
    (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) : Prop :=
  (∀ k : aux_sym_2924 × aux_sym_899, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l, aux_sym_40 aux_sym_9065 c a = aux_sym_40 aux_sym_9065 c b → aux_sym_30 (aux_sym_69 w) x a = aux_sym_30 (aux_sym_69 w) x b

lemma iff_of_option_lem_6 {aux_sym_9065 : Option aux_sym_5128 ↪ (aux_sym_3296 → F)} {aux_sym_4323 : Option aux_sym_3127 ↪ (aux_sym_6157 → F)} (h0 : aux_sym_9065 none = 0)
    (h_step_51736 : aux_sym_4323 none = 0) (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool))
    (x : aux_sym_5128 → aux_sym_7815 l) (w : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F) :
    AuxNs4019 aux_sym_9065 (optionDef_29 aux_sym_9065 aux_sym_4323 aux_sym_2767 tg) x w ↔ AuxNs2319 aux_sym_2767 tg x w := by
  simp [AuxNs4019, AuxNs2319, AuxNs288, optionDef_29, eq_of_option_lem_70 h0 h_step_51736, (aux_lem_21362 aux_sym_9065 aux_sym_4323).eq_iff]

lemma card_of_option_lem_3 [Fintype aux_sym_5128] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] [Fintype aux_sym_3296] [Fintype aux_sym_6157]
    {ι : Type} {σ : ℕ} (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (rc : auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 → ι)
    (aux_sym_10513 : aux_sym_5128 × zmodDef l → ι) (rw : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → ι)
    (hσ : card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) ≤ 2 ^ σ) :
    auxDef_9346 (card (aux_sym_2924 × aux_sym_899) + 1000 * card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) * (card aux_sym_3296 + card aux_sym_6157 + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        aux_sym_294 (AuxNs4019 aux_sym_9065 (fun k => z (rc k)) (fun o p => z (aux_sym_10513 (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.aux_sym_209
  have hι : ∀ a : AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨aux_sym_10513 a⟩]
  have hA := card_lem_107 fun k : aux_sym_2924 × aux_sym_899 => aux_sym_8141 (aux_sym_9419.aux_sym_353 (rw (k.1, .inl k.2)))
    (aux_sym_9419.aux_sym_353 (rc (k.1, .inl k.2))) (aux_sym_9419.aux_sym_353 (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := aux_lem_30474 _ _ _ Unit σ (fun z a => aux_sym_40 aux_sym_9065 (fun k => z (rc k)) a)
    (fun z a _ => aux_sym_30 (aux_sym_69 fun k => z (rw k)) (fun o p => z (aux_sym_10513 (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [aux_sym_40] <;>
        first | exact aux_sym_9419.aux_sym_353 _ | exact aux_sym_9419.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [aux_sym_30, aux_sym_69] <;>
        first | exact aux_sym_9419.aux_sym_353 _ | exact aux_sym_9419.const _)
  refine aux_lem_33111 (aux_lem_18852 (aux_lem_26413 hA hB) ?_) fun z => aux_eq_lem_4920 ?_
  · simp [add_assoc]
  · simp only [AuxNs4019, funext_iff, forall_const]

lemma card_le_lem_61 [Fintype aux_sym_5128] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] :
    card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) ≤ 2 * (card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card (aux_sym_5128 × zmodDef l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma card_le_lem_360 [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] (Λ : ℕ) :
    card (auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 (Fin Λ) (Fin Λ)) ≤ card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (zmodDef l) := Fintype.card_pos
  simp only [auxDef_9843, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card aux_sym_2924 * card aux_sym_899 * Λ),
    Nat.mul_le_mul_left (card aux_sym_2924 * card aux_sym_9112 * (2 * Λ + 1)) hB]

lemma aux_lem_23 [Fintype aux_sym_5128] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] (Λ : ℕ) :
    card (auxDef_9843 aux_sym_2924 aux_sym_899 aux_sym_9112 (Fin Λ) (Fin Λ)) + (card (aux_sym_2924 × aux_sym_899) +
      1000 * card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card (aux_sym_5128 × zmodDef l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := card_le_lem_360 (aux_sym_2924 := aux_sym_2924) (aux_sym_899 := aux_sym_899) (aux_sym_9112 := aux_sym_9112) (l := l) Λ
  have h2 := card_le_lem_61 (aux_sym_2924 := aux_sym_2924) (aux_sym_899 := aux_sym_899) (aux_sym_9112 := aux_sym_9112) (aux_sym_5128 := aux_sym_5128) (l := l)
  have h3 : card (aux_sym_2924 × aux_sym_899) ≤ card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) = A at *
  generalize card (aux_sym_5128 × zmodDef l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma aux_sym_10171 [Fintype aux_sym_5128] [Fintype aux_sym_3127] [Fintype aux_sym_2924] [Fintype aux_sym_899] [Fintype aux_sym_9112] {R X : Type} {Λ s : ℕ}
    (e : X ≃ aux_sym_5128 × zmodDef l) {aux_sym_9065 : Option aux_sym_5128 ↪ (Fin Λ → F)} {aux_sym_4323 : Option aux_sym_3127 ↪ (Fin Λ → F)}
    (h0 : aux_sym_9065 none = 0) (h_step_51736 : aux_sym_4323 none = 0) {aux_sym_2767 : (R → F) → aux_sym_2924 → aux_sym_899 → F}
    {tg : (R → F) → aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
    (hF : aux_sym_6047 s fun κ => optionDef_29 aux_sym_9065 aux_sym_4323 (aux_sym_2767 κ) (tg κ)) (hΛ : card (AuxNs5020 (aux_sym_2924 × aux_sym_9112) aux_sym_5128 l) ≤ 2 ^ Λ) :
    auxDef_9346 (s + 10 ^ 6 * (card aux_sym_2924 * card (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) + card (aux_sym_5128 × zmodDef l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l) → F => aux_sym_294 (AuxNs2319 (aux_sym_2767 fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.aux_sym_209
  have h := aux_sym_6047.use (hF.aux_sym_9758 (Sum.inl ∘ Sum.inl)) (card_of_option_lem_3 aux_sym_9065 Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine aux_lem_33111 (aux_lem_18852 h ?_) fun z =>
    aux_eq_lem_4920 (iff_of_option_lem_6 h0 h_step_51736 _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [aux_lem_23 (aux_sym_2924 := aux_sym_2924) (aux_sym_899 := aux_sym_899) (aux_sym_9112 := aux_sym_9112) (aux_sym_5128 := aux_sym_5128) (l := l) Λ]

end FinsetCardNs6
end
end aux_sym_4249.AuxNs385
