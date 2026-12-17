module
public import Proofs.Finset.FinsetCardSum80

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

def aux_sym_864 {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, aux_sym_294 (S j = 1 ∧ ν j = p) * v j

namespace AuxNs1185
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma aux_eq_zero_lem_360 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : aux_sym_864 S ν v p = 0 := by
  exact Finset.sum_eq_zero fun j _ => by rw [aux_sym_7818 fun h' => h j h'.1 h'.2, zero_mul]

lemma aux_eq_lem_6067 (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : aux_sym_864 S ν v (ν j) = v j := by
  unfold aux_sym_864
  rw [Fintype.sum_eq_single j fun i hi => by
    rw [aux_sym_7818 fun h' => hi (h h'.1 hj h'.2), zero_mul], aux_eq_lem_2840 ⟨hj, rfl⟩, one_mul]

lemma aux_iff_lem_1519 (h : Set.InjOn ν {j | S j = 1}) {p : P} : aux_sym_864 S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  constructor
  · intro h1
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [aux_eq_zero_lem_360 hn] at h1
    exact zero_ne_one h1
  · rintro ⟨j, hj, rfl⟩
    exact (aux_eq_lem_6067 h hj).trans hj

lemma aux_eq_lem_1714 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    aux_sym_864 (aux_sym_864 S ν S) ν' (aux_sym_864 S ν v) p = aux_sym_864 S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, aux_sym_294 (aux_sym_864 S ν S q = 1 ∧ ν' q = p) * (aux_sym_294 (S j = 1 ∧ ν j = q) * v j) =
      aux_sym_294 (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [aux_sym_7818 (p := S j = 1 ∧ ν j = q) fun h' => hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [aux_eq_lem_6067 h hj]; simp [hj]
    · simp [hj]
  calc aux_sym_864 (aux_sym_864 S ν S) ν' (aux_sym_864 S ν v) p
      = ∑ q, aux_sym_294 (aux_sym_864 S ν S q = 1 ∧ ν' q = p) * ∑ j, aux_sym_294 (S j = 1 ∧ ν j = q) * v j := rfl
    _ = ∑ j, ∑ q, aux_sym_294 (aux_sym_864 S ν S q = 1 ∧ ν' q = p) * (aux_sym_294 (S j = 1 ∧ ν j = q) * v j) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => key j

end

variable [Val]

def AuxNs3215 (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (aux_sym_8606 : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, aux_sym_8606 S → Set.InjOn (ν S) {j | S j = 1}) ∧
  aux_sym_5976 s fun x : J ⊕ (J ⊕ P) × Kv → F => aux_sym_294 (aux_sym_8606 (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    aux_sym_864 (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def AuxNs2296 {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (aux_sym_8606 : (zmodDef T × Q → F) → Prop)
    (ν : (zmodDef T × Q → F) → zmodDef T × Q → zmodDef T × Q') : Prop :=
  (∀ S, aux_sym_8606 S → Set.InjOn (ν S) {p | S p = 1}) ∧
  AuxNs5964 s fun x : zmodDef T → Q ⊕ (Q ⊕ Q') × Kv → F => aux_sym_294 (aux_sym_8606 (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = aux_sym_864 (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → zmodDef T) (S : zmodDef T × Q → F) (p : zmodDef T × Q) : zmodDef T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma aux_lem_7443 (ν : (Q → F) → Q → Q₁) (sh : Q₁ → zmodDef T) (S v : zmodDef T × Q → F) (g : zmodDef T) (p : Q₁) :
    aux_sym_864 S (shift ν sh S) v (g + sh p, p) =
      aux_sym_864 (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  simp only [aux_sym_864]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => Finset.sum_eq_zero fun q _ => by
    rw [aux_sym_7818, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * _) (aux_eq_lem_4920 ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩

lemma AuxNs3215.shift {aux_sym_8606 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : AuxNs3215 s Kv aux_sym_8606 ν) (sh : Q₁ → zmodDef T) :
    AuxNs2296 s Kv (fun S => ∀ g, aux_sym_8606 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [AuxNs1185.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := aux_lem_20457 (T := T) (aux_lem_20789 h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv =>
      (Sum.elim (fun q => ((0 : zmodDef T), Sum.inl q))
        (fun c => (c.1.elim (fun _ => 0) sh, Sum.inr c)) i : zmodDef T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine aux_lem_11290 H le_rfl fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, prod_eq_lem_128]
    refine aux_eq_lem_4920 ⟨fun ⟨hG, hO⟩ g => ⟨hG g, fun p k => ?_⟩, fun H => ⟨fun g => (H g).1, fun g q k => ?_⟩⟩
    · rw [hO, aux_lem_7443]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (aux_lem_7443 ν sh (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma AuxNs2296.comp {G : (zmodDef T × Q → F) → Prop} {ν : (zmodDef T × Q → F) → zmodDef T × Q → zmodDef T × Q₁}
    {G' : (zmodDef T × Q₁ → F) → Prop} {ν' : (zmodDef T × Q₁ → F) → zmodDef T × Q₁ → zmodDef T × Q₂}
    (h : AuxNs2296 s (Option Kv) G ν) (h' : AuxNs2296 s' Kv G' ν') :
    AuxNs2296 (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (aux_sym_864 S (ν S) S))
      fun S p => ν' (aux_sym_864 S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ => ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : aux_sym_864 S (ν S) S (ν S p₁) = 1 := (aux_eq_lem_6067 (h.1 S hG) h₁).trans h₁
    have a₂ : aux_sym_864 S (ν S) S (ν S p₂) = 1 := (aux_eq_lem_6067 (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q => .inl (.inl q)) fun c =>
        c.1.elim (fun q => c.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun q₁ => .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ => .inr (q₁, none)) fun c =>
        c.1.elim (fun q₁ => .inr (q₁, some c.2)) fun q₂ => .inl (.inr (.inr q₂, c.2))
    have H := sum_lem_71 (B := Q₁ × Option Kv)
      (aux_lem_7235 (aux_lem_22940 h.2 (f := fun z i => z (r₁ i)) fun i => ⟨r₁ i, id, fun _ => rfl⟩)
        (aux_lem_22940 h'.2 (f := fun z i => z (r₂ i)) fun i => ⟨r₂ i, id, fun _ => rfl⟩))
    refine aux_lem_11290 H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x => ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← aux_eq_lem_15625]
    refine (ZmodFinsetNs5.sum_eq_lem_914 (fun g (c : Q₁ × Option Kv) => aux_sym_864 (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b => ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) => aux_sym_864 (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g => funext fun c => by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k => ?_⟩
      rw [hO, aux_eq_lem_1714 (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o => by cases o <;> rfl⟩, ?_, fun g q k => ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, aux_eq_lem_1714 (h.1 _ hG)]

lemma AuxNs2296.mono {G : (zmodDef T × Q → F) → Prop} {ν : (zmodDef T × Q → F) → zmodDef T × Q → zmodDef T × Q₂}
    (h : AuxNs2296 s Kv G ν) (hs : s ≤ s') : AuxNs2296 s' Kv G ν := by
  exact ⟨h.1, aux_lem_11290 h.2 hs fun _ => rfl⟩

omit [Val] in
lemma aux_lem_17546 {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → zmodDef T) {S : zmodDef T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : zmodDef T) :
    wt (fun p => aux_sym_864 S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  have hsub : ({p | aux_sym_864 S (shift ν (fun p => ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      Finset.univ.biUnion fun d => ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q => S (g - ι d, q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, aux_iff_lem_1519 h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  unfold wt
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.card_image_le

end AuxNs1185
end
end aux_sym_4249.AuxNs385
