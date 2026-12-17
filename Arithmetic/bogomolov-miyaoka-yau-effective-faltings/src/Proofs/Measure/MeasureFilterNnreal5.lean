module

public import Proofs.General.AuxModule46
public import Proofs.ZMod.ZmodPrimeNnreal5

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

def aux_decl_877 {α : Type} : aux_sym_7815 α → ℕ
  | .atom _ => 1
  | .sup x y => aux_decl_877 x + aux_decl_877 y
  | .inf x y => aux_decl_877 x + aux_decl_877 y
theorem aux_eq_lem_15621 {α β : Type} (f : α → β) (x : aux_sym_7815 α) : aux_decl_877 (x.map f) = aux_decl_877 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [aux_sym_7861 L] [aux_sym_7861 L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem aux_le_lem_5951 (x : aux_sym_7815 α) : 1 ≤ aux_decl_877 x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem aux_exists_lem_67 {q : α → Prop} {x : aux_sym_7815 α} (hx : x.AuxNs366 q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem aux_le_lem_7850 (a a' b b' : L) : AuxStruct315.aux_decl_247 (a ⊔ b) (a' ⊔ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9554 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), AuxStruct315.aux_le_lem_9554 a a' b]

private theorem aux_le_lem_2142 (a a' b b' : L) : AuxStruct315.aux_decl_247 (a ⊓ b) (a' ⊓ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9678 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), AuxStruct315.aux_le_lem_9678 a a' b]

private theorem aux_le_lem_8813 (a a' b b' : L) :
    |AuxStruct315.rel a b - AuxStruct315.rel a' b'| ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  rw [AuxStruct315.aux_eq_lem_3486, AuxStruct315.aux_eq_lem_3486, abs_le]
  constructor <;> linarith [AuxStruct315.aux_le_lem_7259 a a' b, AuxStruct315.aux_le_lem_7259 a' b' b, AuxStruct315.aux_le_lem_7259 a' a b',
    AuxStruct315.aux_le_lem_7259 a b b', AuxStruct315.aux_le_lem_9282 a a', AuxStruct315.aux_le_lem_9282 a' a, AuxStruct315.aux_le_lem_9282 b b',
    AuxStruct315.aux_le_lem_9282 b' b]

private theorem aux_le_lem_6753 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : AuxStruct315.aux_decl_247 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [AuxStruct315.aux_sym_4634 S S', AuxStruct315.aux_sym_4634 (f S) (f S')]

theorem eval_le_lem_26 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : aux_sym_7815 α}
    (hx : x.AuxNs366 fun a => (O ≤ s a ∧ s a ≤ M) ∧ AuxStruct315.aux_decl_247 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ AuxStruct315.aux_decl_247 (f (x.eval s)) (x.eval b) ≤ (5 * aux_decl_877 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := aux_exists_lem_67 hx
    exact (AuxStruct315.aux_le_lem_7355 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [aux_decl_877]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨aux_sym_4537, aux_sym_3501⟩ := ih hx.1
    obtain ⟨my, aux_sym_8322⟩ := ih' hx.2
    refine ⟨⟨aux_sym_4537.1.trans le_sup_left, sup_le aux_sym_4537.2 my.2⟩, ?_⟩
    have h₁ := aux_le_lem_6753 inf len aux_sym_4537 my
    have h₂ := aux_le_lem_7850 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := AuxStruct315.aux_le_lem_7107 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [aux_sym_7815.eval, aux_decl_877]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨aux_sym_4537, aux_sym_3501⟩ := ih hx.1
    obtain ⟨my, aux_sym_8322⟩ := ih' hx.2
    refine ⟨⟨le_inf aux_sym_4537.1 my.1, inf_le_left.trans aux_sym_4537.2⟩, ?_⟩
    have h₂ := aux_le_lem_2142 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [aux_sym_7815.eval, aux_decl_877, inf _ _ my.1]
    push_cast
    linarith

theorem eval_le_lem_6 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : aux_sym_7815 α}
    (hx : x.AuxNs366 fun a => (O ≤ s a ∧ s a ≤ M) ∧ AuxStruct315.aux_decl_247 (f (s a)) (b a) ≤ e)
    (hy : y.AuxNs366 fun a => (O ≤ s a ∧ s a ≤ M) ∧ AuxStruct315.aux_decl_247 (f (s a)) (b a) ≤ e) :
    |AuxStruct315.rel (x.eval s) (y.eval s) - AuxStruct315.rel (x.eval b) (y.eval b)| ≤ 5 * (aux_decl_877 x + aux_decl_877 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := aux_exists_lem_67 hx
    exact (AuxStruct315.aux_le_lem_7355 ..).trans ha
  obtain ⟨aux_sym_4537, aux_sym_3501⟩ := eval_le_lem_26 inf len hx
  obtain ⟨my, aux_sym_8322⟩ := eval_le_lem_26 inf len hy
  have e₁ := abs_le.1 (len _ aux_sym_4537.1 aux_sym_4537.2)
  have e₂ := abs_le.1 (len _ (le_inf aux_sym_4537.1 my.1) (inf_le_left.trans aux_sym_4537.2))
  have e₃ := abs_le.1 (aux_le_lem_8813 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [AuxStruct315.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end aux_sym_4249.AuxNs4096.AuxNs5507
