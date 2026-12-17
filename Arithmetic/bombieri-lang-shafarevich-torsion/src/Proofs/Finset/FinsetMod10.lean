module

public import Proofs.Integration.IntegralLogFinset
public import Proofs.Finset.FinsetSumEq3

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev AuxNs2836 (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def aux_sym_201 (T : (∀ v, X v) → ℚ) (x : AuxNs2836 T) : ℚ := T x.1

def aux_sym_9018 (T : (∀ v, X v) → ℚ) (v : V) : Setoid (AuxNs2836 T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem aux_nonempty_lem_91 (hT : T ≠ 0) : Nonempty (AuxNs2836 T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem aux_ne_zero_lem_242 (hT : T ≠ 0) : aux_sym_201 T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem aux_eq_lem_7496 {x x' : AuxNs2836 T} (h : ∀ v, aux_sym_9018 T v x x') : x = x' := Subtype.ext (funext h)

private theorem aux_eq_lem_15687 {P : Type} [Fintype P] (π : P → V) :
    (aux_sym_6193 (aux_sym_201 T) fun p x => x.1 (π p)) = aux_sym_6193 T fun p x => x (π p) := by
  classical
  funext z
  rw [aux_sym_6193, aux_sym_6193, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem aux_eq_lem_13658 [Nonempty V] (y : V → AuxNs119) : G.val (aux_sym_2072 T y) = auxDef_3963 G (aux_sym_201 T) y (aux_sym_9018 T) := by
  have h : (aux_sym_6193 T fun v x => x v) = T := funext fun z => by
    rw [aux_sym_6193, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← aux_eq_lem_15687 fun v => v, aux_eq_lem_13511]
  rfl

theorem aux_eq_lem_15065 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → AuxNs119) :
    G.val (aux_sym_2072 (auxDef_8697 T A) y) = auxDef_3963 G (aux_sym_201 T) y fun p => aux_sym_9018 T p.1 := by
  have h : auxDef_8697 T A = aux_sym_6193 T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => aux_lem_8135 Iff.rfl
  rw [h, ← aux_eq_lem_15687 Prod.fst, aux_eq_lem_13511]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem aux_eq_lem_15495 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : logDef_80 T v = aux_decl_424 (aux_sym_9018 T v) := by
  classical
  rw [logDef_80, aux_decl_424, aux_sym_9018, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def auxDef_5931 (h : AuxNs3525 T ξ Y Γ ρ) : MulAction Γ (AuxNs2836 T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem aux_sym_8260 (h : AuxNs3525 T ξ Y Γ ρ) (e : E) : aux_sym_9018 T (.inl false) ≤ aux_sym_9018 T (.inr e) :=
  fun x x' hx => h.aux_sym_724 x.1 x'.1 x.2 x'.2 hx e

theorem aux_le_lem_3202 (h : AuxNs3525 T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : aux_sym_9018 T (.inr e) ≤ aux_sym_9018 T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem aux_lem_30958 (h : AuxNs3525 T ξ Y Γ ρ) (g : Γ) (x : AuxNs2836 T) :
    letI := auxDef_5931 h; aux_sym_201 T (g • x) = aux_sym_201 T x := h.inv g x.1

theorem aux_lem_23718 (h : AuxNs3525 T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := auxDef_5931 h; AuxNs2368 Γ (aux_sym_9018 T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem aux_lem_32431 (h : AuxNs3525 T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := auxDef_5931 h; AuxNs341 Γ (aux_sym_9018 T v) := by
  let := auxDef_5931 h
  have end' : ∀ s, AuxNs341 Γ (aux_sym_9018 T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (aux_sym_8260 h e)]

end chain

end aux_sym_4249.AuxNs65.AuxNs439
