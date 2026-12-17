module
public import Proofs.Finset.FinsetCardOption93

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

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma card_lem_167 {B : Type} [Fintype B] {p : (zmodDef T → ι ⊕ B → F) → Prop} {q : (zmodDef T → ι → F) → Prop}
    (h : AuxNs5964 s fun x => aux_sym_294 (p x)) (f : (zmodDef T → ι → F) → zmodDef T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : AuxNs5964 (card B + s) fun x => aux_sym_294 (q x) :=
  aux_lem_11290 (sum_lem_71 h) le_rfl fun x => (ZmodFinsetNs5.sum_eq_lem_914 (f x) fun b => e x b).symm

lemma aux_lem_33436 {p q : (zmodDef T → ι → F) → Prop} (h : AuxNs5964 s fun x => aux_sym_294 (p x)) (h' : AuxNs5964 s' fun x => aux_sym_294 (q x)) :
    AuxNs5964 (s + s') fun x => aux_sym_294 (p x ∧ q x) :=
  aux_lem_11290 (aux_lem_7235 h h') le_rfl fun x => aux_eq_lem_15625 _ _

lemma card_lem_131 {I : Type} [Fintype I] {p : I → (zmodDef T → ι → F) → Prop} (h : ∀ i, AuxNs5964 s fun x => aux_sym_294 (p i x)) :
    AuxNs5964 (card I * s) fun x => aux_sym_294 (∀ i, p i x) := by
  have key (S : Finset I) : AuxNs5964 (S.card * s) fun x => aux_sym_294 (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact aux_lem_11290 (aux_sym_8938.loc (T := T) (aux_lem_2250 (s := 0) (ι := ι))) (by simp) fun x => by simp [aux_sym_294]
    | insert a S ha ih =>
      exact aux_lem_11290 (aux_lem_33436 (h a) ih) (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x => by simp [forall_eq_or_imp]
  exact aux_lem_11290 (key univ) (by simp) fun x => by simp

variable [Fintype J] [Fintype J']

def aux_sym_3872 (Kv : Type) (s : ℕ) (aux_sym_8606 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  aux_sym_5976 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => aux_sym_294 (aux_sym_8606 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = aux_sym_192 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def AuxNs2885 (Kv : Type) (s : ℕ) (aux_sym_8606 : (zmodDef T × J → C → F) → Prop)
    (Ψ : (zmodDef T × J → C → F) → zmodDef T × J → Option (zmodDef T × P)) : Prop :=
  AuxNs5964 s fun x : zmodDef T → (J ⊕ P) × (C ⊕ Kv) → F => aux_sym_294 (aux_sym_8606 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = aux_sym_192 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma AuxNs2885.mono {aux_sym_8606 : (zmodDef T × J → C → F) → Prop} {Ψ : (zmodDef T × J → C → F) → zmodDef T × J → Option (zmodDef T × P)}
    (h : AuxNs2885 Kv s aux_sym_8606 Ψ) (hs : s ≤ s') : AuxNs2885 Kv s' aux_sym_8606 Ψ :=
  aux_lem_11290 h hs fun _ => rfl

lemma aux_sym_3872.aux_sym_7617 {aux_sym_8606 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : aux_sym_3872 Kv s aux_sym_8606 φ) (d : P → zmodDef T) :
    AuxNs2885 Kv s (fun c => ∀ g, aux_sym_8606 fun a => c (g, a)) fun c => aux_sym_7617 d fun g => φ fun a => c (g, a) := by
  refine aux_lem_11290 (aux_lem_20457 (T := T) (aux_lem_20789 h fun y => ((Sum.elim 0 d y.1 : zmodDef T), y))) le_rfl fun x => ?_
  rw [← prod_eq_lem_133]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r => ?_⟩
    rw [hm (g + d p) p r, aux_eq_lem_6897]
  · intro H
    refine ⟨fun g => (H g).1, fun g p r => ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := aux_eq_lem_6897 (d := d) (φ := fun g => φ fun a t => x g (.inl a, .inl t))
      (fun o => x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

def aux_sym_3818 {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  aux_sym_192 (aux_sym_7063 Ψ) (c · t) o

lemma AuxNs2885.aux_sym_158 [Fintype C] [Fintype Kv] {aux_sym_8606 : (zmodDef T × J → C → F) → Prop} {h_step_37771 : (zmodDef T × J' → C → F) → Prop}
    {Ψ : (zmodDef T × J → C → F) → zmodDef T × J → Option (zmodDef T × (J' ⊕ P))}
    {h_step_17131 : (zmodDef T × J' → C → F) → zmodDef T × J' → Option (zmodDef T × Q)} (h : AuxNs2885 Kv s aux_sym_8606 Ψ) (h' : AuxNs2885 Kv s' h_step_37771 h_step_17131) :
    AuxNs2885 Kv (card J' * (card C + card Kv) + (s + s')) (fun c => aux_sym_8606 c ∧ h_step_37771 (aux_sym_3818 (Ψ c) c))
      fun c => aux_sym_158 (Ψ c) (h_step_17131 (aux_sym_3818 (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun a => .inl (.inl a, i.2)) fun k => k.elim (fun j => .inr (j, i.2)) fun p => .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun j => .inr (j, i.2)) fun q => .inl (.inr (.inl q), i.2)
  have H := aux_lem_33436 (aux_lem_22940 (f := fun z i => z (r1 i)) h fun i => ⟨r1 i, id, fun _ => rfl⟩)
    (aux_lem_22940 (f := fun z i => z (r2 i)) h' fun i => ⟨r2 i, id, fun _ => rfl⟩)
  let c : (zmodDef T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → zmodDef T × J → C → F := fun x o t => x o.1 (.inl o.2, .inl t)
  have H2 := card_lem_167 (q := fun x => (aux_sym_8606 (c x) ∧ h_step_37771 (aux_sym_3818 (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = aux_sym_192 (aux_sym_9762.aux_sym_158 (Ψ (c x)) (h_step_17131 (aux_sym_3818 (Ψ (c x)) (c x)))) (fun o => x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g aux_sym_10170 => aux_sym_192 (aux_sym_7063 (Ψ (c x))) (fun o => x o.1 (.inl o.2, aux_sym_10170.2)) (g, aux_sym_10170.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g aux_sym_10170 => aux_sym_192 (aux_sym_7063 (Ψ (c x))) (fun o => x o.1 (.inl o.2, aux_sym_10170.2)) (g, aux_sym_10170.1) := by
      funext g aux_sym_10170
      rw [aux_eq_lem_15878]; exact h1 g (.inl aux_sym_10170.1) aux_sym_10170.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r => ?_⟩
    cases p with
    | inl q => rw [aux_eq_lem_9684]; exact h2 g q r
    | inr p => rw [aux_eq_lem_15151]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r => ?_⟩, hG', fun g q r => ?_⟩
    · cases p with
      | inl j => exact aux_eq_lem_15878 (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [aux_eq_lem_15151] at e; exact e
    · have e := hq g (.inl q) r; rw [aux_eq_lem_9684] at e; exact e

end
end aux_sym_4249.AuxNs385.aux_sym_9762
