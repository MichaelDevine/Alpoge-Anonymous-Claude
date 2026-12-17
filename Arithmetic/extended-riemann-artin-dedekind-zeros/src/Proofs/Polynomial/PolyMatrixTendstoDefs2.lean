module

public import Proofs.Convex.ConvexPolyFilter
public import Proofs.Convex.ConvexMeasureIntegralEq2
public import Proofs.Matrix.MatrixTendstoNhdsDefs6

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)

structure aux_sym_10314 : Type 1 where
  V : Type
  X : V → Type
  [fld_298 : Fintype V]
  [fld_386 : DecidableEq V]
  [h_step_24426 : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → AuxNs119
  wt : ∀ v, X v → ℝ
  aux_sym_6643 : ℝ

attribute [instance] aux_sym_10314.fld_298 aux_sym_10314.fld_386 aux_sym_10314.h_step_24426

def aux_sym_4445 (p : AuxNs119) : AuxNs119 := !₂[p 0, -p 1]

namespace aux_sym_10314
def aux_sym_9299 (F : Flat) (a : aux_sym_10314) : ℝ := (auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 a.T a.wt + a.aux_sym_6643
open Classical in
def ex (F : Flat) (G : ℝ) (a : aux_sym_10314) : ℝ := if a.T = 0 then 0 else Real.exp (a.aux_sym_9299 F / G)
def aux_decl_350 (a : aux_sym_10314) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.aux_sym_6643

def up (a : aux_sym_10314) (c : ℝ) : aux_sym_10314 := { a with aux_sym_6643 := a.aux_sym_6643 + c }
def auxDef_7188 (a : aux_sym_10314) (T : (∀ v, a.X v) → ℚ) : aux_sym_10314 := { a with T := T }
def aux_sym_5931 (a : aux_sym_10314) (y : a.V → AuxNs119) (wt : ∀ v, a.X v → ℝ) (aux_sym_6643 : ℝ) : aux_sym_10314 :=
  { a with y := y, wt := wt, aux_sym_6643 := aux_sym_6643 }
def aux_sym_226 (a : aux_sym_10314) (t : ℝ) : aux_sym_10314 := a.aux_sym_5931 (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.aux_sym_6643)
def shift (a : aux_sym_10314) (c : AuxNs119) : aux_sym_10314 := a.aux_sym_5931 (fun v => a.y v + c) a.wt a.aux_sym_6643
def aux_sym_159 (a : aux_sym_10314) : aux_sym_10314 := a.aux_sym_5931 (fun v => aux_sym_4445 (a.y v)) a.wt a.aux_sym_6643

def mul (a b : aux_sym_10314) : aux_sym_10314 where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  h_step_24426 := Sum.rec a.h_step_24426 b.h_step_24426
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  aux_sym_6643 := a.aux_sym_6643 + b.aux_sym_6643

open Classical in
def aux_sym_303 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → AuxNs119) : aux_sym_10314 where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  aux_sym_6643 := 0

open Classical in
def aux_sym_5038 (a : aux_sym_10314) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → AuxNs119) : aux_sym_10314 where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  h_step_24426 := Sum.rec a.h_step_24426 fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  aux_sym_6643 := a.aux_sym_6643

open Classical in
def aux_sym_1333 {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ)
    (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def optionDef_2 (a : aux_sym_10314) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → aux_sym_10314) : aux_sym_10314 where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  h_step_24426 := Sum.rec a.h_step_24426 fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    aux_sym_1333 (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).aux_sym_6643 else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  aux_sym_6643 := a.aux_sym_6643

open Classical in
def auxDef_14259 (a : aux_sym_10314) (v₀ : a.V) (g : a.X v₀ → ℝ) : aux_sym_10314 :=
  a.aux_sym_5931 a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.aux_sym_6643
end aux_sym_10314

structure AuxStruct15 (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → AuxNs119)
    (y' : V' → AuxNs119) : Type 1 where
  Z : Type
  [zmodDef_169 : Fintype Z]
  place : Z → AuxNs119
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) →
    A z x₁ x₁' = A z x₂ x₂'

attribute [instance] AuxStruct15.zmodDef_169

def aux_sym_10314.AuxNs57 (a b : aux_sym_10314) : Prop :=
  ∃ S : AuxStruct15 ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.aux_decl_350 x ≤ b.aux_decl_350 x'

def aux_sym_10314.aux_sym_7606 : aux_sym_10314 → aux_sym_10314 → Prop := Relation.ReflTransGen aux_sym_10314.AuxNs57

def aux_sym_10314.AuxNs6552 (a b : aux_sym_10314) : Prop :=
  ∃ (S : AuxStruct15 (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i =
      if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.aux_decl_350 x ≤ b.aux_decl_350 x'

structure aux_sym_340 (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [h_step_45488 : Fintype L]
  [h_step_39781 : DecidableEq L]
  [h_step_24426 : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → AuxNs119
  wt : ∀ l, X l → ℝ
  aux_sym_6643 : ℝ

attribute [instance] aux_sym_340.h_step_45488 aux_sym_340.h_step_39781 aux_sym_340.h_step_24426

namespace aux_sym_340
variable {A B : Type}
def aux_sym_6549 (e : aux_sym_340 A) : ℝ := ⨆ l, ‖e.d l‖
def aux_decl_350 (e : aux_sym_340 A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.aux_sym_6643
def up (e : aux_sym_340 A) (c : ℝ) : aux_sym_340 A := { e with aux_sym_6643 := e.aux_sym_6643 + c }
def aux_sym_226 (e : aux_sym_340 A) (t : ℝ) : aux_sym_340 A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, aux_sym_6643 := t * e.aux_sym_6643 }
def aux_sym_159 (e : aux_sym_340 A) : aux_sym_340 A := { e with d := fun l => aux_sym_4445 (e.d l) }
def aux_sym_254 (e : aux_sym_340 A) (f : B → A) : aux_sym_340 B := { e with T := fun b => e.T (f b) }

open Classical in
def aux_decl_189 (A : Type) [Fintype A] : aux_sym_340 A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  aux_sym_6643 := 0

def mul (e : aux_sym_340 A) (e' : aux_sym_340 B) : aux_sym_340 (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  h_step_24426 := Sum.rec e.h_step_24426 e'.h_step_24426
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  aux_sym_6643 := e.aux_sym_6643 + e'.aux_sym_6643

open Classical in
def aux_decl_151 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, aux_sym_340 (A p)) : aux_sym_340 (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  aux_sym_6643 := ∑ p, (e p).aux_sym_6643

open Classical in
def aux_sym_7739 {ι : Type} [Fintype ι] (a : ι → aux_sym_340 A) : aux_sym_340 (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  h_step_24426 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then
    aux_sym_10314.aux_sym_1333 (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).aux_sym_6643) fun p o => o.elim 0 ((a p.1).wt p.2)
  aux_sym_6643 := 0

def AuxNs57 (e e' : aux_sym_340 A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : AuxStruct15 ℚ e.X e'.X e.d e'.d,
    (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.aux_decl_350 x ≤ e'.aux_decl_350 x'

def aux_sym_7606 : aux_sym_340 A → aux_sym_340 A → Prop := Relation.ReflTransGen AuxNs57
def Eqv (e e' : aux_sym_340 A) : Prop := e.aux_sym_7606 e' ∧ e'.aux_sym_7606 e
def AuxNs5089 [Fintype A] (e : aux_sym_340 A) : Prop := e.Eqv (aux_decl_189 A)
end aux_sym_340

def aux_sym_307 {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : aux_sym_340 B) (u : aux_sym_340 A) (k : B → A → ℚ) :
    aux_sym_10314 where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  h_step_24426 := Sum.rec t.h_step_24426 u.h_step_24426
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  aux_sym_6643 := t.aux_sym_6643 + u.aux_sym_6643

open Classical in
def aux_sym_352 {A : Type} [Fintype A] (s : ℝ) (t u : aux_sym_340 A) : aux_sym_10314 :=
  (aux_sym_307 s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def aux_sym_5631 {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → aux_sym_340 A)
    (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) : aux_sym_10314 :=
  (aux_sym_307 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def aux_sym_340.aux_sym_5421 (F : Flat) {A : Type} [Fintype A] (τ : aux_sym_340 A) : ℝ := (aux_sym_352 0 τ (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F

def AuxNs1708 (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, aux_sym_340 (A σ)) (t : R → ∀ σ, aux_sym_340 (A σ)) (r : aux_sym_9784 C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (aux_sym_5631 s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def AuxNs641 {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, aux_sym_340 (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).aux_sym_6549) 𝒰 (𝓝 0)

end aux_sym_4249.AuxNs65
