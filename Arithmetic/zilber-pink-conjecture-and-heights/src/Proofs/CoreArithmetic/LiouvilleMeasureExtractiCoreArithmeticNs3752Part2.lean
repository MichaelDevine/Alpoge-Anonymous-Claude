module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiFlatConvexMeasureEq
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)

structure CoreArithmeticNs3752 : Type 1 where
  V : Type
  X : V → Type
  [val_fld_646 : Fintype V]
  [val_fld_830 : DecidableEq V]
  [prop_fld_1054 : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → EuclideanPlaneR2
  wt : ∀ v, X v → ℝ
  polynomial_rings_lt_lem_158 : ℝ

attribute [instance] CoreArithmeticNs3752.val_fld_646 CoreArithmeticNs3752.val_fld_830 CoreArithmeticNs3752.prop_fld_1054

def coreArithmeticDef_1164 (p : EuclideanPlaneR2) : EuclideanPlaneR2 := !₂[p 0, -p 1]

namespace CoreArithmeticNs3752
def IsMatrixDetNeZeroPred8 (F : Flat) (a : CoreArithmeticNs3752) : ℝ := (coreArithmeticDef_2422 F.toLogPlacedTensorCost a.y).IsAbsExistsPred88 a.T a.wt + a.polynomial_rings_lt_lem_158
open Classical in
def ex (F : Flat) (G : ℝ) (a : CoreArithmeticNs3752) : ℝ := if a.T = 0 then 0 else Real.exp (a.IsMatrixDetNeZeroPred8 F / G)
def witt_subspace_eq_lem_40 (a : CoreArithmeticNs3752) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.polynomial_rings_lt_lem_158

def up (a : CoreArithmeticNs3752) (c : ℝ) : CoreArithmeticNs3752 := { a with polynomial_rings_lt_lem_158 := a.polynomial_rings_lt_lem_158 + c }
def IsCoreArithmeticEqPred1516 (a : CoreArithmeticNs3752) (T : (∀ v, a.X v) → ℚ) : CoreArithmeticNs3752 := { a with T := T }
def core_arithmetic_mem_lem_676 (a : CoreArithmeticNs3752) (y : a.V → EuclideanPlaneR2) (wt : ∀ v, a.X v → ℝ) (polynomial_rings_lt_lem_158 : ℝ) : CoreArithmeticNs3752 :=
  { a with y := y, wt := wt, polynomial_rings_lt_lem_158 := polynomial_rings_lt_lem_158 }
def tensorLiouvilleDef_6 (a : CoreArithmeticNs3752) (t : ℝ) : CoreArithmeticNs3752 := a.core_arithmetic_mem_lem_676 (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.polynomial_rings_lt_lem_158)
def shift (a : CoreArithmeticNs3752) (c : EuclideanPlaneR2) : CoreArithmeticNs3752 := a.core_arithmetic_mem_lem_676 (fun v => a.y v + c) a.wt a.polynomial_rings_lt_lem_158
def matrix_lt_lem (a : CoreArithmeticNs3752) : CoreArithmeticNs3752 := a.core_arithmetic_mem_lem_676 (fun v => coreArithmeticDef_1164 (a.y v)) a.wt a.polynomial_rings_lt_lem_158

def mul (a b : CoreArithmeticNs3752) : CoreArithmeticNs3752 where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  prop_fld_1054 := Sum.rec a.prop_fld_1054 b.prop_fld_1054
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  polynomial_rings_lt_lem_158 := a.polynomial_rings_lt_lem_158 + b.polynomial_rings_lt_lem_158

open Classical in
def tensor_liouville_prop_lem_2 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → EuclideanPlaneR2) : CoreArithmeticNs3752 where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := 0

open Classical in
def IsTensorLiouvillePropPred4 (a : CoreArithmeticNs3752) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) : CoreArithmeticNs3752 where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  prop_fld_1054 := Sum.rec a.prop_fld_1054 fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  polynomial_rings_lt_lem_158 := a.polynomial_rings_lt_lem_158

open Classical in
def coreArithmeticDef_350 {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ)
    (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def coreArithmeticDef_46 (a : CoreArithmeticNs3752) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → CoreArithmeticNs3752) : CoreArithmeticNs3752 where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  prop_fld_1054 := Sum.rec a.prop_fld_1054 fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    coreArithmeticDef_350 (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).polynomial_rings_lt_lem_158 else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  polynomial_rings_lt_lem_158 := a.polynomial_rings_lt_lem_158

open Classical in
def coreArithmeticDef_2944 (a : CoreArithmeticNs3752) (v₀ : a.V) (g : a.X v₀ → ℝ) : CoreArithmeticNs3752 :=
  a.core_arithmetic_mem_lem_676 a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.polynomial_rings_lt_lem_158
end CoreArithmeticNs3752

structure CoreArithmeticStruct8 (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlaneR2)
    (y' : V' → EuclideanPlaneR2) : Type 1 where
  Z : Type
  [zmodDef_224 : Fintype Z]
  place : Z → EuclideanPlaneR2
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) →
    A z x₁ x₁' = A z x₂ x₂'

attribute [instance] CoreArithmeticStruct8.zmodDef_224

def CoreArithmeticNs3752.CoreArithmeticNs24 (a b : CoreArithmeticNs3752) : Prop :=
  ∃ S : CoreArithmeticStruct8 ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 x'

def CoreArithmeticNs3752.TensorLiouvilleNs146 : CoreArithmeticNs3752 → CoreArithmeticNs3752 → Prop := Relation.ReflTransGen CoreArithmeticNs3752.CoreArithmeticNs24

def CoreArithmeticNs3752.PolynomialRingsLemmasNs (a b : CoreArithmeticNs3752) : Prop :=
  ∃ (S : CoreArithmeticStruct8 (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i =
      if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 x'

structure TensorLiouvilleTellNs (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [val_fld_5512 : Fintype L]
  [val_fld_4836 : DecidableEq L]
  [prop_fld_1054 : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → EuclideanPlaneR2
  wt : ∀ l, X l → ℝ
  polynomial_rings_lt_lem_158 : ℝ

attribute [instance] TensorLiouvilleTellNs.val_fld_5512 TensorLiouvilleTellNs.val_fld_4836 TensorLiouvilleTellNs.prop_fld_1054

namespace TensorLiouvilleTellNs
variable {A B : Type}
def sum_mem_of_ideal_lem_10 (e : TensorLiouvilleTellNs A) : ℝ := ⨆ l, ‖e.d l‖
def witt_subspace_eq_lem_40 (e : TensorLiouvilleTellNs A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.polynomial_rings_lt_lem_158
def up (e : TensorLiouvilleTellNs A) (c : ℝ) : TensorLiouvilleTellNs A := { e with polynomial_rings_lt_lem_158 := e.polynomial_rings_lt_lem_158 + c }
def tensorLiouvilleDef_6 (e : TensorLiouvilleTellNs A) (t : ℝ) : TensorLiouvilleTellNs A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, polynomial_rings_lt_lem_158 := t * e.polynomial_rings_lt_lem_158 }
def matrix_lt_lem (e : TensorLiouvilleTellNs A) : TensorLiouvilleTellNs A := { e with d := fun l => coreArithmeticDef_1164 (e.d l) }
def tensorLiouvilleDef_10 (e : TensorLiouvilleTellNs A) (f : B → A) : TensorLiouvilleTellNs B := { e with T := fun b => e.T (f b) }

open Classical in
def polynomialRingsDef_20 (A : Type) [Fintype A] : TensorLiouvilleTellNs A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := 0

def mul (e : TensorLiouvilleTellNs A) (e' : TensorLiouvilleTellNs B) : TensorLiouvilleTellNs (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  prop_fld_1054 := Sum.rec e.prop_fld_1054 e'.prop_fld_1054
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  polynomial_rings_lt_lem_158 := e.polynomial_rings_lt_lem_158 + e'.polynomial_rings_lt_lem_158

open Classical in
def coreArithmeticDef_34 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, TensorLiouvilleTellNs (A p)) : TensorLiouvilleTellNs (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  polynomial_rings_lt_lem_158 := ∑ p, (e p).polynomial_rings_lt_lem_158

open Classical in
def core_arithmetic_eq_lem_17920 {ι : Type} [Fintype ι] (a : ι → TensorLiouvilleTellNs A) : TensorLiouvilleTellNs (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  prop_fld_1054 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then
    CoreArithmeticNs3752.coreArithmeticDef_350 (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).polynomial_rings_lt_lem_158) fun p o => o.elim 0 ((a p.1).wt p.2)
  polynomial_rings_lt_lem_158 := 0

def CoreArithmeticNs24 (e e' : TensorLiouvilleTellNs A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : CoreArithmeticStruct8 ℚ e.X e'.X e.d e'.d,
    (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.witt_subspace_eq_lem_40 x ≤ e'.witt_subspace_eq_lem_40 x'

def TensorLiouvilleNs146 : TensorLiouvilleTellNs A → TensorLiouvilleTellNs A → Prop := Relation.ReflTransGen CoreArithmeticNs24
def Eqv (e e' : TensorLiouvilleTellNs A) : Prop := e.TensorLiouvilleNs146 e' ∧ e'.TensorLiouvilleNs146 e
def WittSubspaceSystemNs [Fintype A] (e : TensorLiouvilleTellNs A) : Prop := e.Eqv (polynomialRingsDef_20 A)
end TensorLiouvilleTellNs

def core_arithmetic_eq_of_matrix_zmod_lem {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : TensorLiouvilleTellNs B) (u : TensorLiouvilleTellNs A) (k : B → A → ℚ) :
    CoreArithmeticNs3752 where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  prop_fld_1054 := Sum.rec t.prop_fld_1054 u.prop_fld_1054
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  polynomial_rings_lt_lem_158 := t.polynomial_rings_lt_lem_158 + u.polynomial_rings_lt_lem_158

open Classical in
def mvpoly_poly_eq_lem_28 {A : Type} [Fintype A] (s : ℝ) (t u : TensorLiouvilleTellNs A) : CoreArithmeticNs3752 :=
  (core_arithmetic_eq_of_matrix_zmod_lem s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def poly_exists_lem_16 {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → TensorLiouvilleTellNs A)
    (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) : CoreArithmeticNs3752 :=
  (core_arithmetic_eq_of_matrix_zmod_lem s (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b) (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def TensorLiouvilleTellNs.wittSubspaceDef_534 (F : Flat) {A : Type} [Fintype A] (τ : TensorLiouvilleTellNs A) : ℝ := (mvpoly_poly_eq_lem_28 0 τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).IsMatrixDetNeZeroPred8 F

def TensorLiouvilleNs54 (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, TensorLiouvilleTellNs (A σ)) (t : R → ∀ σ, TensorLiouvilleTellNs (A σ)) (r : PolynomialRingsNs2058 C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (poly_exists_lem_16 s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def CombinatoricsGraphNs74 {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, TensorLiouvilleTellNs (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).sum_mem_of_ideal_lem_10) 𝒰 (𝓝 0)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
