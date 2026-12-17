module

public import Proofs.General.AuxModule46
public import Proofs.ZMod.ZmodPrimeNnreal42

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
  induction x <;> simp_all [aux_decl_877, aux_sym_7815.map, aux_sym_7815.aux_decl_5]

variable {L L' : Type} [aux_sym_7861 L] [aux_sym_7861 L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type}
  {s : α → L} {b : α → L'}

theorem aux_le_lem_5951 (x : aux_sym_7815 α) : 1 ≤ aux_decl_877 x := by
  induction x <;> simp only [aux_decl_877] <;> omega

private theorem aux_le_lem_7850 (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊔ b) (a' ⊔ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9554 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), AuxStruct315.aux_le_lem_9554 a a' b]

private theorem aux_le_lem_2142 (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊓ b) (a' ⊓ b') ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  have h := AuxStruct315.aux_le_lem_9678 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), AuxStruct315.aux_le_lem_9678 a a' b]

private theorem aux_le_lem_8813 (a a' b b' : L) :
    |AuxStruct315.rel a b - AuxStruct315.rel a' b'| ≤ AuxStruct315.aux_decl_247 a a' + AuxStruct315.aux_decl_247 b b' := by
  rw [abs_le, AuxStruct315.aux_eq_lem_3486, AuxStruct315.aux_eq_lem_3486]
  constructor <;> linarith [AuxStruct315.aux_le_lem_7259 a a' b, AuxStruct315.aux_le_lem_7259 a' b' b,
    AuxStruct315.aux_le_lem_7259 a' a b', AuxStruct315.aux_le_lem_7259 a b b', AuxStruct315.aux_le_lem_9282 a a',
    AuxStruct315.aux_le_lem_9282 a' a, AuxStruct315.aux_le_lem_9282 b b', AuxStruct315.aux_le_lem_9282 b' b]

private theorem aux_le_lem_6753 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L}
    (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) :
    AuxStruct315.aux_decl_247 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  obtain ⟨⟨hO, hM⟩, h_step_27837, hM'⟩ := And.intro h h'
  have mono : ∀ {T U : L}, T ≤ U → O ≤ U → f T ≤ f U := fun hTU hU =>
    inf_eq_left.1 (by rw [← inf _ _ hU, inf_eq_left.2 hTU])
  have hU : O ≤ S ⊔ S' := le_sup_of_le_left hO
  rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (sup_le (mono le_sup_left hU) (mono le_sup_right hU))]
  have m₁ := AuxStruct315.aux_sym_4634 (f S) (f S')
  have m₂ := AuxStruct315.aux_sym_4634 S S'
  rw [← inf S S' h_step_27837] at m₁
  obtain ⟨-, l₁⟩ := abs_le.1 (len _ hU (sup_le hM hM'))
  obtain ⟨-, l₂⟩ := abs_le.1 (len _ (le_inf hO h_step_27837) (inf_le_left.trans hM))
  obtain ⟨l₃, -⟩ := abs_le.1 (len _ hO hM)
  obtain ⟨l₄, -⟩ := abs_le.1 (len _ h_step_27837 hM')
  linarith

private theorem aux_sym_3324 {x : aux_sym_7815 α}
    (hx : x.AuxNs366 fun a => (O ≤ s a ∧ s a ≤ M) ∧ AuxStruct315.aux_decl_247 (f (s a)) (b a) ≤ e) : 0 ≤ e := by
  induction x with
  | atom a => exact (AuxStruct315.aux_le_lem_7355 _ _).trans hx.2
  | sup x y ih _ | inf x y ih _ => exact ih hx.1

theorem eval_le_lem_26 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : aux_sym_7815 α}
    (hx : x.AuxNs366 fun a => (O ≤ s a ∧ s a ≤ M) ∧ AuxStruct315.aux_decl_247 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧
      AuxStruct315.aux_decl_247 (f (x.eval s)) (x.eval b) ≤ (5 * aux_decl_877 x - 4) * e := by
  induction x with
  | atom a => exact ⟨hx.1, by simp only [aux_sym_7815.eval, aux_decl_877]; push_cast; linarith [hx.2]⟩
  | sup x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, aux_sym_3501⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, aux_sym_8322⟩ := ihy hx.2
    refine ⟨⟨le_sup_of_le_left hX, sup_le hX' hY'⟩, ?_⟩
    simp only [aux_sym_7815.eval, aux_decl_877]; push_cast
    linarith [aux_le_lem_6753 inf len ⟨hX, hX'⟩ ⟨hY, hY'⟩, aux_le_lem_7850 (f (x.eval s)) (x.eval b)
      (f (y.eval s)) (y.eval b), AuxStruct315.aux_le_lem_7107 (f (x.eval s ⊔ y.eval s))
      (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)]
  | inf x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, aux_sym_3501⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, aux_sym_8322⟩ := ihy hx.2
    have := aux_le_lem_2142 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have := aux_sym_3324 hx.1
    refine ⟨⟨le_inf hX hY, inf_le_left.trans hX'⟩, ?_⟩
    simp only [aux_sym_7815.eval, aux_decl_877]; rw [inf _ _ hY]; push_cast; linarith

theorem eval_le_lem_6 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : aux_sym_7815 α}
    (hx : x.AuxNs366 fun a => (O ≤ s a ∧ s a ≤ M) ∧ AuxStruct315.aux_decl_247 (f (s a)) (b a) ≤ e)
    (hy : y.AuxNs366 fun a => (O ≤ s a ∧ s a ≤ M) ∧ AuxStruct315.aux_decl_247 (f (s a)) (b a) ≤ e) :
    |AuxStruct315.rel (x.eval s) (y.eval s) - AuxStruct315.rel (x.eval b) (y.eval b)| ≤
      5 * (aux_decl_877 x + aux_decl_877 y) * e := by
  obtain ⟨⟨hX, hX'⟩, aux_sym_3501⟩ := eval_le_lem_26 inf len hx
  obtain ⟨⟨hY, hY'⟩, aux_sym_8322⟩ := eval_le_lem_26 inf len hy
  obtain ⟨h₁, h₂⟩ := abs_le.1 (aux_le_lem_8813 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (len _ hX hX')
  obtain ⟨l₃, l₄⟩ := abs_le.1 (len _ (le_inf hX hY) (inf_le_left.trans hX'))
  have := aux_sym_3324 hx
  rw [abs_le]; unfold AuxStruct315.rel at *; rw [← inf _ _ hY] at h₁ h₂; push_cast
  constructor <;> linarith

end aux_sym_4249.AuxNs4096.AuxNs5507
