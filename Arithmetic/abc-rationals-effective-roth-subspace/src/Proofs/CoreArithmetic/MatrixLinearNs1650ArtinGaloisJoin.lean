module

public import Proofs.ConvexMeasure.HeightsPrimeExistsPred2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650

inductive ArtinGaloisJoinNs (α : Type)
  | atom (a : α)
  | sup (x y : ArtinGaloisJoinNs α)
  | inf (x y : ArtinGaloisJoinNs α)

namespace ArtinGaloisJoinNs
variable {α β γ : Type}
instance : Max (ArtinGaloisJoinNs α) := ⟨sup⟩
instance : Min (ArtinGaloisJoinNs α) := ⟨inf⟩
def eval {L : Type*} [Lattice L] (f : α → L) : ArtinGaloisJoinNs α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f
def polynomial_rings_eq_lem_4 (f : α → ArtinGaloisJoinNs β) : ArtinGaloisJoinNs α → ArtinGaloisJoinNs β
  | atom a => f a
  | sup x y => sup (x.polynomial_rings_eq_lem_4 f) (y.polynomial_rings_eq_lem_4 f)
  | inf x y => inf (x.polynomial_rings_eq_lem_4 f) (y.polynomial_rings_eq_lem_4 f)
def map (f : α → β) (x : ArtinGaloisJoinNs α) : ArtinGaloisJoinNs β := x.polynomial_rings_eq_lem_4 fun a => atom (f a)
def CoreArithmeticNs186 (q : α → Prop) : ArtinGaloisJoinNs α → Prop
  | atom a => q a
  | sup x y => x.CoreArithmeticNs186 q ∧ y.CoreArithmeticNs186 q
  | inf x y => x.CoreArithmeticNs186 q ∧ y.CoreArithmeticNs186 q
def coreArithmeticDef_30 (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) : ArtinGaloisJoinNs α := l.foldr sup x₀
def coreArithmeticDef_104 (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) : ArtinGaloisJoinNs α := l.foldr inf x₀

section h_step_hyp_246
variable {L : Type*} [Lattice L] (f : α → L)
@[simp] theorem core_arithmetic_eq_lem_8836 (a : α) : (atom a).eval f = f a := rfl
@[simp] theorem core_arithmetic_eq_lem_8768 (x y : ArtinGaloisJoinNs α) : (x ⊔ y).eval f = x.eval f ⊔ y.eval f := rfl
@[simp] theorem core_arithmetic_eq_lem_4156 (x y : ArtinGaloisJoinNs α) : (x ⊓ y).eval f = x.eval f ⊓ y.eval f := rfl
@[simp] theorem core_arithmetic_iff_lem_948 (q : α → Prop) (a : α) : (atom a).CoreArithmeticNs186 q ↔ q a := Iff.rfl
@[simp] theorem core_arithmetic_eq_lem_24050 (g : α → ArtinGaloisJoinNs β) (a : α) : (atom a).polynomial_rings_eq_lem_4 g = g a := rfl
@[simp] theorem core_arithmetic_eq_lem_19058 (g : α → ArtinGaloisJoinNs β) (x y : ArtinGaloisJoinNs α) : (x ⊔ y).polynomial_rings_eq_lem_4 g = x.polynomial_rings_eq_lem_4 g ⊔ y.polynomial_rings_eq_lem_4 g := rfl
@[simp] theorem core_arithmetic_eq_lem_5454 (g : α → ArtinGaloisJoinNs β) (x y : ArtinGaloisJoinNs α) : (x ⊓ y).polynomial_rings_eq_lem_4 g = x.polynomial_rings_eq_lem_4 g ⊓ y.polynomial_rings_eq_lem_4 g := rfl
theorem matrix_linear_eq_lem_13820 (h : β → L) (g : α → ArtinGaloisJoinNs β) (x : ArtinGaloisJoinNs α) : (x.polynomial_rings_eq_lem_4 g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem core_arithmetic_eq_of_matrix_lem_12 (h : β → L) (g : α → β) (x : ArtinGaloisJoinNs α) : (x.map g).eval h = x.eval (h ∘ g) := matrix_linear_eq_lem_13820 h _ x
theorem abs_eq_lem_692 (g : α → ArtinGaloisJoinNs β) (h : β → ArtinGaloisJoinNs γ) (x : ArtinGaloisJoinNs α) : (x.polynomial_rings_eq_lem_4 g).polynomial_rings_eq_lem_4 h = x.polynomial_rings_eq_lem_4 fun a => (g a).polynomial_rings_eq_lem_4 h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ sup ih ih'
  | inf x y ih ih' => exact congrArg₂ inf ih ih'
theorem CoreArithmeticNs186.mono {q q' : α → Prop} (h : ∀ a, q a → q' a) {x : ArtinGaloisJoinNs α} (hx : x.CoreArithmeticNs186 q) : x.CoreArithmeticNs186 q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem CoreArithmeticNs186.polynomial_rings_eq_lem_4 {q : α → Prop} {q' : β → Prop} {g : α → ArtinGaloisJoinNs β} (h : ∀ a, q a → (g a).CoreArithmeticNs186 q') {x : ArtinGaloisJoinNs α}
    (hx : x.CoreArithmeticNs186 q) : (x.polynomial_rings_eq_lem_4 g).CoreArithmeticNs186 q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
theorem CoreArithmeticNs186.core_arithmetic_le_lem_10 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : ArtinGaloisJoinNs α}
    (hx : x.CoreArithmeticNs186 fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem polynomial_rings_eq_of_abs_lem (q : α → Prop) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) : (coreArithmeticDef_30 x₀ l).CoreArithmeticNs186 q ↔ x₀.CoreArithmeticNs186 q ∧ ∀ x ∈ l, x.CoreArithmeticNs186 q := by
  induction l with
  | nil => simp [coreArithmeticDef_30]
  | cons y l ih => simp only [coreArithmeticDef_30, List.foldr_cons, CoreArithmeticNs186, List.forall_mem_cons] at ih ⊢; tauto
theorem abs_iff_lem_158 (q : α → Prop) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) : (coreArithmeticDef_104 x₀ l).CoreArithmeticNs186 q ↔ x₀.CoreArithmeticNs186 q ∧ ∀ x ∈ l, x.CoreArithmeticNs186 q := by
  induction l with
  | nil => simp [coreArithmeticDef_104]
  | cons y l ih => simp only [coreArithmeticDef_104, List.foldr_cons, CoreArithmeticNs186, List.forall_mem_cons] at ih ⊢; tauto
theorem core_arithmetic_iff_lem_1010 {x₀ : ArtinGaloisJoinNs α} {l : List (ArtinGaloisJoinNs α)} {b : L} :
    (coreArithmeticDef_30 x₀ l).eval f ≤ b ↔ x₀.eval f ≤ b ∧ ∀ x ∈ l, x.eval f ≤ b := by
  induction l with
  | nil => simp [coreArithmeticDef_30]
  | cons y l ih => simp only [coreArithmeticDef_30, List.foldr_cons, eval, sup_le_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem core_arithmetic_iff_lem_1002 {x₀ : ArtinGaloisJoinNs α} {l : List (ArtinGaloisJoinNs α)} {b : L} :
    b ≤ (coreArithmeticDef_104 x₀ l).eval f ↔ b ≤ x₀.eval f ∧ ∀ x ∈ l, b ≤ x.eval f := by
  induction l with
  | nil => simp [coreArithmeticDef_104]
  | cons y l ih => simp only [coreArithmeticDef_104, List.foldr_cons, eval, le_inf_iff, List.forall_mem_cons] at ih ⊢; tauto
theorem core_arithmetic_eq_lem_9694 (g : α → ArtinGaloisJoinNs β) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (coreArithmeticDef_30 x₀ l).polynomial_rings_eq_lem_4 g = coreArithmeticDef_30 (x₀.polynomial_rings_eq_lem_4 g) (l.map (polynomial_rings_eq_lem_4 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sup _) ih
theorem core_arithmetic_eq_lem_18496 (g : α → ArtinGaloisJoinNs β) (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    (coreArithmeticDef_104 x₀ l).polynomial_rings_eq_lem_4 g = coreArithmeticDef_104 (x₀.polynomial_rings_eq_lem_4 g) (l.map (polynomial_rings_eq_lem_4 g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end h_step_hyp_246
end ArtinGaloisJoinNs

abbrev ArtinGaloisNs1088 (A : Type) := Fin 7 → A
abbrev WittSubspaceNs122 (n : ℕ) := Option (Fin 6 × Fin n)
def WittSubspaceNs122.core_arithmetic_mem_lem_6 {n : ℕ} : WittSubspaceNs122 n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def WittSubspaceNs122.coreArithmeticDef_96 {n : ℕ} : WittSubspaceNs122 n → ℕ
  | none => 0
  | some q => q.2
abbrev MatrixLinearNs1586 (n : ℕ) := WittSubspaceNs122 n × Bool
abbrev ConvexMeasureNs1494 (n : ℕ) := MatrixLinearNs1586 n × Fin n → ℝ≥0

def matrix_linear_exists_lem {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : ArtinGaloisNs1088 A) (E : MatrixLinearNs1586 n → M) : MatrixLinearNs1586 n → M
  | (β, false) => E (β, false) + y β.core_arithmetic_mem_lem_6 • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : WittSubspaceNs122 n → ℝ≥0) : ConvexMeasureNs1494 n := fun q =>
  if (q.2 : ℕ) = q.1.1.coreArithmeticDef_96 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def absDef (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : WittSubspaceNs122 n => β.core_arithmetic_mem_lem_6 ∈ T).card

structure CoreArithmeticModNs (V : Type) (n : ℕ) where
  y : V
  s : WittSubspaceNs122 n → ℝ≥0
  t : WittSubspaceNs122 n → ℝ≥0
  β : ℝ
def CoreArithmeticModNs.map {V V' : Type} {n : ℕ} (f : V → V') (x : CoreArithmeticModNs V n) : CoreArithmeticModNs V' n := ⟨f x.y, x.s, x.t, x.β⟩
def CoreArithmeticModNs.MatrixLinearProductsNs {V : Type} {n : ℕ} (x : CoreArithmeticModNs V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def primeZmodDef_38 {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} (ζ : Heights.SchemesCurvesNs758 W n)
    (E : MatrixLinearNs1586 n → Heights.towerBound → ZMod (p ^ n)) (σ : ℝ) (x : CoreArithmeticModNs (ArtinGaloisNs1088 (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (matrix_linear_exists_lem x.y E) (wt x.s x.t)).step (x.β * σ)

inductive CoreArithmeticNs2806 (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def CoreArithmeticNs2806.map {V V' : Type} (f : V → V') : CoreArithmeticNs2806 V → CoreArithmeticNs2806 V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def CoreArithmeticNs2806.ConvexMeasureSitesNs2 {V : Type} : CoreArithmeticNs2806 V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

structure CoreArithmeticNs3364 where
  A : ℝ
  ε : ℝ
  combinatorics_graph_lt_lem_578 : 0 < A
  ε_pos : 0 < ε

namespace CoreArithmeticNs3364
variable (s : CoreArithmeticNs3364) (n : ℕ) {V : Type} [Zero V]
def N : ℝ := s.ε / s.A
theorem convex_measure_le_lem_744 : 0 < s.N := div_pos s.ε_pos s.combinatorics_graph_lt_lem_578
def convex_measure_eq_lem_7024 (β : WittSubspaceNs122 n) (α : ℝ) : CoreArithmeticModNs V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def core_arithmetic_prop_lem_2 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : CoreArithmeticModNs V n := ⟨0, 0, fun β => ω β.core_arithmetic_mem_lem_6, γ * s.N⟩
def sum_ne_zero_of_abs_lem (z : V) (T : Finset (Fin 7)) (θ : ℝ) : CoreArithmeticModNs V n :=
  ⟨z, fun β => if β.core_arithmetic_mem_lem_6 ∈ T then 1 else 0, 0, absDef n T * s.A - θ * s.N⟩
def M : ArtinGaloisJoinNs (CoreArithmeticModNs V n) :=
  .coreArithmeticDef_104 (.atom (convex_measure_eq_lem_7024 n none s.A)) ((Finset.univ : Finset (WittSubspaceNs122 n)).toList.map fun β =>
    .atom (convex_measure_eq_lem_7024 n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def CoreArithmeticNs16 : ArtinGaloisJoinNs (CoreArithmeticModNs V n) :=
  s.M n ⊓ .coreArithmeticDef_30 (.atom (s.core_arithmetic_prop_lem_2 n 1 1)) ((Finset.univ : Finset (WittSubspaceNs122 n)).toList.map fun β =>
    .atom (convex_measure_eq_lem_7024 n β (s.A + s.ε * s.N)))
def S : CoreArithmeticNs2806 V → ArtinGaloisJoinNs (CoreArithmeticModNs V n)
  | .t z T θ => (s.M n ⊓ .atom (s.sum_ne_zero_of_abs_lem n z T θ)) ⊔ s.CoreArithmeticNs16 n
  | .c ω γ => (s.M n ⊓ .atom (s.core_arithmetic_prop_lem_2 n ω γ)) ⊔ s.CoreArithmeticNs16 n
end CoreArithmeticNs3364

end PlacedTensorLiouville.MatrixLinearNs1650
