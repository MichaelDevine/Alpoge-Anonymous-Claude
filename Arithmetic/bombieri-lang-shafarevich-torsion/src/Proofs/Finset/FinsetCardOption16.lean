module

public import Proofs.Finset.FinsetCardOption43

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
  aux_lem_11290 (sum_lem_71 h) le_rfl fun x => (ZmodFinsetNs5.sum_eq_lem_914 _ (e x)).symm

lemma aux_lem_33436 {p q : (zmodDef T → ι → F) → Prop} (h : AuxNs5964 s fun x => aux_sym_294 (p x)) (h' : AuxNs5964 s' fun x => aux_sym_294 (q x)) :
    AuxNs5964 (s + s') fun x => aux_sym_294 (p x ∧ q x) := aux_lem_11290 (aux_lem_7235 h h') le_rfl fun _ => aux_eq_lem_15625 _ _

lemma card_lem_131 {I : Type} [Fintype I] {p : I → (zmodDef T → ι → F) → Prop} (h : ∀ i, AuxNs5964 s fun x => aux_sym_294 (p i x)) :
    AuxNs5964 (card I * s) fun x => aux_sym_294 (∀ i, p i x) := by
  have key : ∀ S : Finset I, AuxNs5964 (#S * s) fun x => aux_sym_294 (∀ i ∈ S, p i x) := fun S => by
    induction S using Finset.induction_on with
    | empty => exact aux_lem_11290 (aux_sym_267.loc (aux_lem_2250 (s := 0))) (by simp) fun x => by simp
    | insert i S hi ih => exact aux_lem_11290 (aux_lem_33436 (h i) ih) (by simp [hi, add_mul, add_comm]) fun x => by simp
  simpa using key univ

variable [Fintype J] [Fintype J']

def aux_sym_3872 (Kv : Type) (s : ℕ) (aux_sym_8606 : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  aux_sym_5976 s fun x : (J ⊕ P) × (C ⊕ Kv) → F => aux_sym_294 (aux_sym_8606 (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = aux_sym_192 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def AuxNs2885 (Kv : Type) (s : ℕ) (aux_sym_8606 : (zmodDef T × J → C → F) → Prop)
    (Ψ : (zmodDef T × J → C → F) → zmodDef T × J → Option (zmodDef T × P)) : Prop :=
  AuxNs5964 s fun x : zmodDef T → (J ⊕ P) × (C ⊕ Kv) → F => aux_sym_294 (aux_sym_8606 (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = aux_sym_192 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma AuxNs2885.mono {aux_sym_8606 : (zmodDef T × J → C → F) → Prop} {Ψ : (zmodDef T × J → C → F) → zmodDef T × J → Option (zmodDef T × P)}
    (h : AuxNs2885 Kv s aux_sym_8606 Ψ) (hs : s ≤ s') : AuxNs2885 Kv s' aux_sym_8606 Ψ := aux_sym_267.mono h hs

lemma aux_sym_3872.aux_sym_7617 {aux_sym_8606 : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : aux_sym_3872 Kv s aux_sym_8606 φ) (d : P → zmodDef T) :
    AuxNs2885 Kv s (fun c => ∀ g, aux_sym_8606 fun a => c (g, a)) fun c => aux_sym_7617 d fun g => φ fun a => c (g, a) := by
  refine aux_lem_11290 (aux_lem_20457 (aux_lem_20789 h fun y => (y.1.elim 0 d, y))) le_rfl fun x => ?_
  simp only [prod_eq_lem_128, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, forall_and]
  refine aux_eq_lem_4920 (and_congr_right' ⟨fun H g p r => by rw [H, aux_eq_lem_6897], fun H g p r => ?_⟩)
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + d p := ⟨g - d p, by simp⟩
  rw [H, aux_eq_lem_6897]

def aux_sym_3818 {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  aux_sym_192 (aux_sym_7063 Ψ) (c · t) o

lemma AuxNs2885.aux_sym_158 [Fintype C] [Fintype Kv] {aux_sym_8606 : (zmodDef T × J → C → F) → Prop} {h_step_37771 : (zmodDef T × J' → C → F) → Prop}
    {Ψ : (zmodDef T × J → C → F) → zmodDef T × J → Option (zmodDef T × (J' ⊕ P))}
    {h_step_17131 : (zmodDef T × J' → C → F) → zmodDef T × J' → Option (zmodDef T × Q)} (h : AuxNs2885 Kv s aux_sym_8606 Ψ) (h' : AuxNs2885 Kv s' h_step_37771 h_step_17131) :
    AuxNs2885 Kv (card J' * (card C + card Kv) + (s + s')) (fun c => aux_sym_8606 c ∧ h_step_37771 (aux_sym_3818 (Ψ c) c))
      fun c => aux_sym_158 (Ψ c) (h_step_17131 (aux_sym_3818 (Ψ c) c)) := by
  have h1 := aux_lem_22940 (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J ⊕ J' ⊕ P) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inl (.inl a, i.2)) (Sum.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inr p), i.2))))
    h fun _ => aux_sym_9419.aux_sym_353 _
  have h2 := aux_lem_22940 (f := fun (y : (J ⊕ Q ⊕ P) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) → F) (i : (J' ⊕ Q) × (C ⊕ Kv)) =>
    y (i.1.elim (fun a => .inr (a, i.2)) fun p => .inl (.inr (.inl p), i.2))) h' fun _ => aux_sym_9419.aux_sym_353 _
  refine aux_lem_11290 (card_lem_167 (aux_lem_33436 h1 h2) (fun x g i => aux_sym_192 (aux_sym_7063 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
    (fun o => x o.1 (.inl o.2, i.2)) (g, i.1)) fun x b => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := J'), Sum.forall (α := Q), aux_eq_lem_9684, aux_eq_lem_15151]
  constructor
  · rintro ⟨⟨g1, e1⟩, g2, e2⟩
    obtain rfl : b = fun g i => aux_sym_192 (aux_sym_7063 (Ψ fun o t => x o.1 (.inl o.2, .inl t)))
        (fun o => x o.1 (.inl o.2, i.2)) (g, i.1) :=
      funext₂ fun g i => ((e1 g).1 i.1 i.2).trans (aux_eq_lem_15878 _ (g, i.1)).symm
    exact ⟨rfl, ⟨g1, g2⟩, fun g => ⟨e2 g, (e1 g).2⟩⟩
  · rintro ⟨rfl, ⟨g1, g2⟩, e⟩
    exact ⟨⟨g1, fun g => ⟨fun _ _ => aux_eq_lem_15878 .., (e g).2⟩⟩, g2, fun g => (e g).1⟩

end
end aux_sym_4249.AuxNs385.aux_sym_9762
