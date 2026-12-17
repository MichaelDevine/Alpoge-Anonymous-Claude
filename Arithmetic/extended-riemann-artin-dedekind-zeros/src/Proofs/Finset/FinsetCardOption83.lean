module

public import Proofs.Finset.FinsetCard31
public import Proofs.Norm.NormFinsetCardLe3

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

variable {l : ℕ} {Λ Λ' : Type}

def prodDef_17 (V : Val) (φ : @aux_sym_1505 V) (u : @aux_sym_6599 V → aux_sym_7815 l) : aux_sym_7418 := ∏ p, @aux_sym_1505.ev V φ fun r => u r p

def AuxNs2525 (𝓜 : aux_sym_10920 l) (V : Val) : Prop := ∀ φ : @aux_sym_1505 V, 𝓜.aux_sym_6738 (@aux_sym_6599 V) (prodDef_17 V φ)

lemma of_option_lem_51 {𝓜 : aux_sym_10920 l} {f : (Λ → aux_sym_7815 l) → aux_sym_7418} (h : 𝓜.aux_sym_6738 Λ f) (r : Λ → Option Λ')
    (t : Λ → zmodDef l) :
    𝓜.aux_sym_6738 Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, hf⟩ := h
  refine ⟨k, fun x => (arg x).bind r, fun x => sh x + (arg x).elim 0 t, fun a => ?_⟩
  simp only [hf]
  congr 1
  funext x p
  cases arg x <;> simp [add_assoc]

lemma aux_lem_8931 (𝓜 : aux_sym_10920 l) (k : 𝓜.aux_sym_2821) : 𝓜.aux_sym_6738 (𝓜.aux_sym_6599 k) (𝓜.base k) :=
  ⟨k, some, 0, fun a => by simp⟩

lemma aux_lem_974 (V : Val) (φ : @aux_sym_1505 V) : @aux_sym_1448 V _ l (2 ^ l) (prodDef_17 V φ) := by
  letI := V
  refine ⟨Empty, zmodDef l, inferInstance, inferInstance, fun c t => .inl (t, c), fun _ => φ,
    by simp, by simp, fun x => ?_⟩
  simp [prodDef_17]

lemma AuxNs2525.aux_sym_105 {𝓜 : aux_sym_10920 l} {V : Val} (h : AuxNs2525 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.aux_sym_6738 Λ fun a => aux_sym_294 (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  convert of_option_lem_51 (h (.inl fun w => if q (w 0) (w 1) then 1 else 0))
    (Sum.elim ![i, j, none] fun _ => none) 0 using 2 with a
  simp only [prodDef_17, aux_sym_1505.ev, Sum.elim_inl, ← prod_eq_lem_128]
  congr 1
  funext p
  split_ifs <;> simp_all

def AuxNs5922 (𝓜 : aux_sym_10920 l) (D aux_sym_1403 i : ℕ) (Λ : Type) (f : (Λ → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  (f = 1 ∨ 𝓜.aux_sym_6738 Λ f) ∧ (∀ a, AuxNs6840 0 i (f a)) ∧ ∀ a, aux_sym_2804 D (f a) ≤ 2 ^ aux_sym_1403

section
variable {𝓜 : aux_sym_10920 l} {D aux_sym_1403 i : ℕ} {V : Val}
lemma AuxNs5922.aux_sym_9758 {f : (Λ → aux_sym_7815 l) → aux_sym_7418} (h : AuxNs5922 𝓜 D aux_sym_1403 i Λ f) (r : Λ → Option Λ') :
    AuxNs5922 𝓜 D aux_sym_1403 i Λ' fun a => f fun j => (r j).elim 0 a :=
  ⟨h.1.imp (fun e => by subst e; rfl) fun h' => by simpa using of_option_lem_51 h' r 0,
    fun _ => h.2.1 _, fun _ => h.2.2 _⟩
lemma AuxNs5922.aux_sym_194 {f : (Λ → aux_sym_7815 l) → aux_sym_7418} (h : f = 1 ∨ 𝓜.aux_sym_6738 Λ f) (hs : ∀ a, AuxNs5954 (f a)) :
    AuxNs5922 𝓜 D aux_sym_1403 i Λ f :=
  ⟨h, fun a => (hs a).aux_sym_2, fun a => (hs a).aux_sym_9458.trans (one_le_pow₀ one_le_two)⟩
lemma AuxNs5922.aux_sym_62 : AuxNs5922 𝓜 D aux_sym_1403 i Λ 1 := .aux_sym_194 (.inl rfl) fun _ => AuxNs5954.aux_sym_62
lemma AuxNs5922.eq (h : AuxNs2525 𝓜 V) (j k : Λ) : AuxNs5922 𝓜 D aux_sym_1403 i Λ fun a => aux_sym_294 (a j = a k) :=
  .aux_sym_194 (.inr (by simpa [← funext_iff] using h.aux_sym_105 (· = ·) (some j) (some k))) fun _ => .aux_sym_294 _
lemma AuxNs5922.aux_sym_2745 (h : AuxNs2525 𝓜 V) (c : aux_sym_7418) (hc : c = 0 ∨ c = 1) : AuxNs5922 𝓜 D aux_sym_1403 i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .aux_sym_194 (.inr (by simpa using h.aux_sym_105 (fun _ _ => False) none none)) fun _ => ⟨0, by simp⟩
  · exact AuxNs5922.aux_sym_62
lemma AuxNs5922.mono {i'} {f : (Λ → aux_sym_7815 l) → aux_sym_7418} (e : i ≤ i') (h : AuxNs5922 𝓜 D aux_sym_1403 i Λ f) :
    AuxNs5922 𝓜 D aux_sym_1403 i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma AuxNs5922.aux_sym_111 (h : AuxNs2525 𝓜 V) (hV : V.AuxNs149 D 0 i) (hm : 2 * 2 ^ l ≤ aux_sym_1403) (φ : @aux_sym_1505 V)
    (r : @aux_sym_6599 V → Λ) (t : @aux_sym_6599 V → zmodDef l) :
    AuxNs5922 𝓜 D aux_sym_1403 i Λ fun a => prodDef_17 V φ fun j p => a (r j) (p + t j) := by
  letI := V
  exact ⟨.inr (by simpa using of_option_lem_51 (h φ) (some ∘ r) t),
    fun a => aux_sym_5976.aux_sym_2 (aux_lem_974 V φ) hV fun x => a (r x.1) (x.2 + t x.1),
    fun a => (aux_sym_5976.aux_sym_9458 (aux_lem_974 V φ) hV fun x => a (r x.1) (x.2 + t x.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_le_lem_195 : card (aux_sym_7815 l) ≤ 2 ^ 2 ^ l := by
  simp
end

abbrev aux_sym_2050 {𝓜 : aux_sym_10920 l} {V : Val} (h : AuxNs2525 𝓜 V) (D aux_sym_1403 : ℕ) : AuxNs3363 where
  W := aux_sym_7815 l
  aux_sym_6738 := AuxNs5922 𝓜 D aux_sym_1403
  aux_sym_9758 := AuxNs5922.aux_sym_9758
  eq := AuxNs5922.eq h
  aux_sym_2745 := AuxNs5922.aux_sym_2745 h
  mono := AuxNs5922.mono
  D := D
  aux_sym_1403 := aux_sym_1403
  lw := 2 ^ l
  aux_sym_2 h := h.2.1
  aux_sym_2804 h := h.2.2
  card := card_le_lem_195

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev aux_sym_9353 (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × optionDef_97 × H
def aux_sym_2902 (H G : Type) [Fintype H] (β ld : ℕ) : aux_sym_9353 H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (aux_sym_3695 k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (auxDef_6900 (card H) β ld k.2.1)
instance : ∀ k, Fintype (aux_sym_2902 H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def auxDef_2104 (A : aux_sym_4547 (aux_sym_7815 l)) (B : H → aux_sym_8605 (aux_sym_7815 l) H G β ld) : ∀ k, (aux_sym_2902 H G β ld k → aux_sym_7815 l) → aux_sym_7418
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_le_lem_262 (k : aux_sym_9353 H) :
    card (aux_sym_2902 H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with k | k
  · have : ∀ a b, aux_sym_3695 a b ≤ 8 := by decide
    show card (Bool × Fin 4 ⊕ Fin (aux_sym_3695 k.1 k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_add_right_of_le (by have := this k.1 k.2.1; omega)
  · have : auxDef_6900 (card H) β ld k.2.1 ≤ ld + 1 + 2 * β * card H := by
      cases k.2.1 <;> simp [auxDef_6900]
    show card (Bool × Fin β ⊕ (Bool × G) × Fin (auxDef_6900 (card H) β ld k.2.1)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith

def aux_sym_6281 (V : Val) {J : Type} [Fintype J] (A : J → aux_sym_4547 (aux_sym_7815 l)) (B : J → H → aux_sym_8605 (aux_sym_7815 l) H G β ld) :
    aux_sym_10920 l where
  aux_sym_2821 := @aux_sym_1505 V ⊕ J × aux_sym_9353 H
  aux_sym_6599 := Sum.elim (fun _ => @aux_sym_6599 V) fun k => aux_sym_2902 H G β ld k.2
  aux_sym_4725 := fun
    | .inl _ => inferInstanceAs (Fintype (@aux_sym_6599 V))
    | .inr k => inferInstanceAs (Fintype (aux_sym_2902 H G β ld k.2))
  base := fun | .inl φ => prodDef_17 V φ | .inr k => auxDef_2104 (A k.1) (B k.1) k.2
end

theorem aux_le_lem_3627 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ)
    {aux_sym_5750 V : Val} {D i₀ s m : ℕ} {p : AuxNs841} (hD : 0 < D) (hle : aux_sym_5750.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m →
      @aux_sym_6308 V D j p l s ∧ @aux_sym_7208 V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : aux_sym_10920 l) (h : AuxNs2525 𝓜 aux_sym_5750), card 𝓜.aux_sym_2821 ≤ card (@aux_sym_1505 aux_sym_5750) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.aux_sym_6599 k) ≤ aux_sym_5750.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @aux_sym_1448 V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m →
        aux_sym_7695 (aux_sym_2050 h D' (2 * s)) p j ∧ aux_sym_7051 (aux_sym_2050 h D' (2 * s)) p j fl β ld := by
  letI := V
  choose hX hR using fun j : Fin m => hg (i₀ + j) (by omega) (by omega)
  choose A hA1 hA2 using hX
  choose B hB1 aux_sym_4104 using hR
  let 𝓜 := aux_sym_6281 aux_sym_5750 A B
  have h : AuxNs2525 𝓜 aux_sym_5750 := fun φ => aux_lem_8931 𝓜 (.inl φ)
  have key : ∀ D' ≥ D, ∀ (j : Fin m) (k : aux_sym_9353 H),
      (∀ a, AuxNs6840 (i₀ + j) (i₀ + j + 1) (auxDef_2104 (A j) (B j) k a) ∧
        aux_sym_2804 D (auxDef_2104 (A j) (B j) k a) ≤ 2 ^ (2 * s)) →
      AuxNs5922 𝓜 D' (2 * s) (i₀ + j + 1) _ (auxDef_2104 (A j) (B j) k) := fun D' hD' j k hk =>
    ⟨.inr (aux_lem_8931 𝓜 (.inr (j, k))), fun a => (hk a).1.mono (Nat.zero_le _) le_rfl,
      fun a => (aux_le_lem_6744 hD hD' _).trans (hk a).2⟩
  refine ⟨𝓜, h, ?_, ?_, ?_, ?_⟩
  · show card (@aux_sym_1505 aux_sym_5750 ⊕ Fin m × aux_sym_9353 H) ≤ _
    simp [optionDef_97, sq]
    ring_nf
    rfl
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin aux_sym_5750.a) ≤ _
      simp
      omega
    · exact (card_le_lem_262 k.2).trans (Nat.le_add_left _ _)
  · rintro (φ | ⟨j, (k | k)⟩)
    · exact (aux_sym_5976.lift' hle (aux_lem_974 aux_sym_5750 φ)).mono hs fun _ => rfl
    · exact (hA2 j _ _ _).1
    · exact (aux_sym_4104 j _ _ _).1
  · intro D' hD' j h1 h2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    refine ⟨?_, fun q => ?_⟩
    · obtain ⟨ψ, h_step_20810, h_step_5535⟩ := hA1 j
      exact ⟨A j, ⟨ψ, fun x => (h_step_20810 x).aux_sym_19 hD hD', h_step_5535⟩, fun row st side =>
        key D' hD' j (.inl (row, st, side)) (hA2 j row st side).2⟩
    · exact ⟨B j q, fun x => (hB1 j q x).aux_sym_19 hD hD', fun st v =>
        key D' hD' j (.inr (q, st, v)) (aux_sym_4104 j q st v).2⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
