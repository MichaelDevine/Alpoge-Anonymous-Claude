module

public import Proofs.Measure.MeasureAlgHomZmod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096

inductive aux_sym_7815 (α : Type)
  | atom (a : α)
  | sup (x y : aux_sym_7815 α)
  | inf (x y : aux_sym_7815 α)

namespace aux_sym_7815
variable {α β γ : Type}
instance : Max (aux_sym_7815 α) := ⟨sup⟩
instance : Min (aux_sym_7815 α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : aux_sym_7815 α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def aux_decl_5 (f : α → aux_sym_7815 β) : aux_sym_7815 α → aux_sym_7815 β
  | atom a => f a
  | sup x y => sup (x.aux_decl_5 f) (y.aux_decl_5 f)
  | inf x y => inf (x.aux_decl_5 f) (y.aux_decl_5 f)
def map (f : α → β) (x : aux_sym_7815 α) : aux_sym_7815 β := x.aux_decl_5 fun a => atom (f a)
def AuxNs366 (q : α → Prop) : aux_sym_7815 α → Prop
  | atom a => q a
  | sup x y => x.AuxNs366 q ∧ y.AuxNs366 q
  | inf x y => x.AuxNs366 q ∧ y.AuxNs366 q
def listDef_3 (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) : aux_sym_7815 α := l.foldr sup x₀
def listDef_6 (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) : aux_sym_7815 α := l.foldr inf x₀

section h_step_192
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem eval_eq_lem_46 (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem eval_eq_lem_45 (x y : aux_sym_7815 α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem eval_eq_lem_21 (x y : aux_sym_7815 α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem aux_iff_lem_1905 (q : α → Prop) (a : α) : (atom a).AuxNs366 q ↔ q a := Iff.rfl
@[simp] theorem aux_eq_lem_15492 (g : α → aux_sym_7815 β) (a : α) : (atom a).aux_decl_5 g = g a := rfl
@[simp] theorem aux_eq_lem_12328 (g : α → aux_sym_7815 β) (x y : aux_sym_7815 α) : (x ⊔ y).aux_decl_5 g = x.aux_decl_5 g ⊔ y.aux_decl_5 g := rfl
@[simp] theorem aux_eq_lem_3629 (g : α → aux_sym_7815 β) (x y : aux_sym_7815 α) : (x ⊓ y).aux_decl_5 g = x.aux_decl_5 g ⊓ y.aux_decl_5 g := rfl
theorem eval_eq_lem_132 (h : β → L) (g : α → aux_sym_7815 β) (x : aux_sym_7815 α) : (x.aux_decl_5 g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem eval_eq_lem_5 (h : β → L) (g : α → β) (x : aux_sym_7815 α) : (x.map g).eval h = x.eval (h ∘ g) := eval_eq_lem_132 h _ x
theorem aux_eq_lem_7270 (g : α → aux_sym_7815 β) (h : β → aux_sym_7815 γ) (x : aux_sym_7815 α) : (x.aux_decl_5 g).aux_decl_5 h = x.aux_decl_5 fun a => (g a).aux_decl_5 h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem AuxNs366.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : aux_sym_7815 α} (hx : x.AuxNs366 q) : x.AuxNs366 q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem AuxNs366.aux_decl_5 {q : α → Prop} {q' : β → Prop} {g : α → aux_sym_7815 β} (h : ∀ a, q a → (g a).AuxNs366 q') {x : aux_sym_7815 α}
    (hx : x.AuxNs366 q) : (x.aux_decl_5 g).AuxNs366 q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem AuxNs366.aux_lem_80 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : aux_sym_7815 α}
    (hx : x.AuxNs366 fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem aux_lem_4021 (q : α → Prop) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) : (listDef_3 x₀ l).AuxNs366 q ↔ x₀.AuxNs366 q ∧ ∀ x ∈ l, x.AuxNs366 q := by
  induction l with
  | nil => simp [listDef_3]
  | cons y l ih => simp only [listDef_3, List.foldr_cons, AuxNs366, List.forall_mem_cons] at ih ⊢; tauto
theorem iff_of_list_lem_6 (q : α → Prop) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) : (listDef_6 x₀ l).AuxNs366 q ↔ x₀.AuxNs366 q ∧ ∀ x ∈ l, x.AuxNs366 q := by
  induction l with
  | nil => simp [listDef_6]
  | cons y l ih => simp only [listDef_6, List.foldr_cons, AuxNs366, List.forall_mem_cons] at ih ⊢; tauto
theorem eval_iff_of_list_lem_2 {x₀ : aux_sym_7815 α} {l : List (aux_sym_7815 α)} {b : L} :
    (listDef_3 x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [listDef_3]
  | cons y l ih => simp only [listDef_3, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem eval_iff_of_list_lem {x₀ : aux_sym_7815 α} {l : List (aux_sym_7815 α)} {b : L} :
    b ≤ (listDef_6 x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [listDef_6]
  | cons y l ih => simp only [listDef_6, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem eq_of_list_lem_60 (g : α → aux_sym_7815 β) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (listDef_3 x₀ l).aux_decl_5 g = listDef_3 (x₀.aux_decl_5 g) (l.map (aux_decl_5 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem eq_of_list_lem_111 (g : α → aux_sym_7815 β) (x₀ : aux_sym_7815 α) (l : List (aux_sym_7815 α)) :
    (listDef_6 x₀ l).aux_decl_5 g = listDef_6 (x₀.aux_decl_5 g) (l.map (aux_decl_5 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end h_step_192
end aux_sym_7815

abbrev aux_sym_3628 (A : Type) := Fin 7 → A
abbrev aux_sym_788 (n : ℕ) := Option (Fin 6 × Fin n)
def aux_sym_788.aux_sym_73 {n : ℕ} : aux_sym_788 n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def aux_sym_788.aux_decl_404 {n : ℕ} : aux_sym_788 n → ℕ
  | none => 0
  | some q => q.2
abbrev AuxStruct196 (n : ℕ) := aux_sym_788 n × Bool
abbrev aux_sym_7418 (n : ℕ) := AuxStruct196 n × Fin n → ℝ≥0

def aux_sym_53 {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : aux_sym_3628 A) (E : AuxStruct196 n → M) : AuxStruct196 n → M
  | (β, false) => E (β, false) + y β.aux_sym_73 • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : aux_sym_788 n → ℝ≥0) : aux_sym_7418 n := fun q =>
  if (q.2 : ℕ) = q.1.1.aux_decl_404 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def aux_sym_5 (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : aux_sym_788 n => β.aux_sym_73 ∈ T).card

structure AuxNs470 (V : Type) (n : ℕ) where
  y : V
  s : aux_sym_788 n → ℝ≥0
  t : aux_sym_788 n → ℝ≥0
  β : ℝ
def AuxNs470.map {V V' : Type} {n : ℕ} (f : V → V') (x : AuxNs470 V n) : AuxNs470 V' n := ⟨f x.y, x.s, x.t, x.β⟩
def AuxNs470.AuxNs11 {V : Type} {n : ℕ} (x : AuxNs470 V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def aux_sym_7011 {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} (ζ : AuxNs1028.AuxNs5297 W n)
    (E : AuxStruct196 n → AuxNs1028.aux_sym_1797 → ZMod (p ^ n)) (σ : ℝ) (x : AuxNs470 (aux_sym_3628 (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (aux_sym_53 x.y E) (wt x.s x.t)).step (x.β * σ)

inductive AuxNs4792 (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def AuxNs4792.map {V V' : Type} (f : V → V') : AuxNs4792 V → AuxNs4792 V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def AuxNs4792.AuxNs149 {V : Type} : AuxNs4792 V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure AuxStruct286 where
  A : ℝ
  ε : ℝ
  aux_sym_8143 : 0 < A
  ε_pos : 0 < ε

namespace AuxStruct286
variable (s : AuxStruct286) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem aux_sym_2120 : 0 < s.N := div_pos s.ε_pos s.aux_sym_8143
def aux_sym_10069 (β : aux_sym_788 n) (α : ℝ) : AuxNs470 V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def aux_sym_23 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : AuxNs470 V n := ⟨0, 0, fun β => ω β.aux_sym_73, γ * s.N⟩
def aux_sym_3679 (z : V) (T : Finset (Fin 7)) (θ : ℝ) : AuxNs470 V n :=
  ⟨z, fun β => if β.aux_sym_73 ∈ T then 1 else 0, 0, aux_sym_5 n T * s.A - θ * s.N⟩
def M : aux_sym_7815 (AuxNs470 V n) :=
  .listDef_6 (.atom (aux_sym_10069 n none s.A)) ((Finset.univ : Finset (aux_sym_788 n)).toList.map fun β =>
    .atom (aux_sym_10069 n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def AuxStruct4 : aux_sym_7815 (AuxNs470 V n) :=
  s.M n ⊓ .listDef_3 (.atom (s.aux_sym_23 n 1 1)) ((Finset.univ : Finset (aux_sym_788 n)).toList.map fun β =>
    .atom (aux_sym_10069 n β (s.A + s.ε * s.N)))
def S : AuxNs4792 V → aux_sym_7815 (AuxNs470 V n)
  | .t z T θ => (s.M n ⊓ .atom (s.aux_sym_3679 n z T θ)) ⊔ s.AuxStruct4 n
  | .c ω γ => (s.M n ⊓ .atom (s.aux_sym_23 n ω γ)) ⊔ s.AuxStruct4 n
end AuxStruct286

end aux_sym_4249.AuxNs4096
