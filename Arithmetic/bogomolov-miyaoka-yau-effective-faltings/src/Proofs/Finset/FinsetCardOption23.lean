module

public import Proofs.Finset.FinsetCardSum40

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

lemma aux_eq_zero_lem_360 {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : aux_sym_864 S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [aux_sym_7818 fun e => h j e.1 e.2, zero_mul]

lemma aux_eq_lem_6067 (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : aux_sym_864 S ν v (ν j) = v j := by
  rw [aux_sym_864, Fintype.sum_eq_single j fun i hi => by rw [aux_sym_7818 fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma aux_iff_lem_1519 (h : Set.InjOn ν {j | S j = 1}) {p : P} : aux_sym_864 S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [aux_eq_zero_lem_360 fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [aux_eq_lem_6067 h hj, hj]

lemma aux_eq_lem_1714 (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    aux_sym_864 (aux_sym_864 S ν S) ν' (aux_sym_864 S ν v) p = aux_sym_864 S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, aux_sym_294 (aux_sym_864 S ν S q = 1 ∧ ν' q = p) * (aux_sym_294 (S j = 1 ∧ ν j = q) * v j) =
      aux_sym_294 (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [aux_sym_7818 (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [aux_eq_lem_6067 h hj, hj]
    · simp [hj]
  conv_rhs => rw [aux_sym_864, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [aux_sym_864.eq_1 S ν v, mul_sum]

lemma aux_eq_lem_15946 (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | aux_sym_864 S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((aux_iff_lem_1519 h).2 ⟨i, hi, rfl⟩) ((aux_iff_lem_1519 h).2 ⟨j, hj, rfl⟩) e)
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
  rw [aux_sym_864, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (aux_eq_lem_4920 (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [aux_sym_7818, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma AuxNs3215.shift {aux_sym_8606 : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : AuxNs3215 s Kv aux_sym_8606 ν) (sh : Q₁ → zmodDef T) :
    AuxNs2296 s Kv (fun S => ∀ g, aux_sym_8606 fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [AuxNs1185.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine aux_lem_11290 (aux_lem_20457 (aux_lem_20789 h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prod_eq_lem_128, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine aux_eq_lem_4920 (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, aux_lem_7443]
  · rw [← sub_add_cancel g (sh p), H, aux_lem_7443]

lemma AuxNs2296.comp {G : (zmodDef T × Q → F) → Prop} {ν : (zmodDef T × Q → F) → zmodDef T × Q → zmodDef T × Q₁}
    {G' : (zmodDef T × Q₁ → F) → Prop} {ν' : (zmodDef T × Q₁ → F) → zmodDef T × Q₁ → zmodDef T × Q₂}
    (h : AuxNs2296 s (Option Kv) G ν) (h' : AuxNs2296 s' Kv G' ν') :
    AuxNs2296 (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (aux_sym_864 S (ν S) S))
      fun S p => ν' (aux_sym_864 S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => aux_eq_lem_15946 (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine aux_lem_11290 (sum_lem_71 (aux_lem_7235 (aux_lem_22940 (f := fun y i => y (r₁ i)) h.2 fun _ => .aux_sym_353 _)
    (aux_lem_22940 (f := fun y i => y (r₂ i)) h'.2 fun _ => .aux_sym_353 _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, aux_eq_lem_2442, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : zmodDef T × Q => x p.1 (.inl p.2)) = S
  refine (ZmodFinsetNs5.sum_eq_lem_914 (fun g b => aux_sym_864 S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : zmodDef T × Q₁ => u p.1 (p.2, none)) = aux_sym_864 S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← aux_eq_lem_1714 (h.1 S g₁)]
      exact congrArg (aux_sym_864 _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (aux_eq_lem_1714 (h.1 S g₁) _ _).symm⟩

lemma AuxNs2296.mono {G : (zmodDef T × Q → F) → Prop} {ν : (zmodDef T × Q → F) → zmodDef T × Q → zmodDef T × Q₂}
    (h : AuxNs2296 s Kv G ν) (hs : s ≤ s') : AuxNs2296 s' Kv G ν := ⟨h.1, aux_sym_267.mono h.2 hs⟩

omit [Val] in
lemma aux_lem_17546 {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → zmodDef T) {S : zmodDef T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : zmodDef T) :
    wt (fun p => aux_sym_864 S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (aux_iff_lem_1519 h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end AuxNs1185
end
end aux_sym_4249.AuxNs385
