module

public import Proofs.Polynomial.PolyFilterLogNe2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

@[reducible] def aux_sym_10363 (X : V → Type) (Y : A → Type) : V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a

instance (X : V → Type) (Y : A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)] : ∀ p, Fintype (aux_sym_10363 X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))

abbrev AuxStruct302 (B Z W V : Type) (X : V → Type) : Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ

namespace AuxStruct302

def auxDef_12120 (B : Type) (T : (∀ v, X v) → ℚ) : AuxStruct302 B Unit Unit V X := fun _ _ => T

def aux_sym_6806 (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z' W' V X') : AuxStruct302 B (Z × Z') (W × W') V fun v => X v × X' v := fun z w =>
  aux_sym_4249.aux_sym_6806 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

def aux_sym_9569 (n : ℕ) (T : AuxStruct302 B Z W V X) : AuxStruct302 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i

def push (h : V → V') (T : AuxStruct302 B Z W V X) : AuxStruct302 B Z W V' fun _ => ∀ v, X v :=
  fun z w => aux_sym_4249.push h (T z w)

def AuxNs451 [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z W V X') : Prop :=
  ∃ L : ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = aux_decl_727 L (T z w) x

def AuxNs57 [Fintype B] [DecidableEq B] [Fintype Z] (S : AuxStruct302 B Z' W' V X) (T : AuxStruct302 B Z W V X) : Prop :=
  ∃ (f : B → Z → Z') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

def aux_decl_17 [Fintype B] [DecidableEq B] [Fintype Z] (T : AuxStruct302 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ z : B → Z, (∏ b, θ b (z b)) * T z (fun b => u b (z b)) x

def sumDef_5 [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T : AuxStruct302 B Z W V X) (node : A → B)
    (x : ∀ p, aux_sym_10363 X (fun _ : A => Z × W) p) : ℚ :=
  open Classical in
  ∑ z : B → Z, ∑ w : B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0

def auxDef_13948 (b : B) (A : Type) : AuxStruct302 B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0

def finsetDef_10 (T : AuxStruct302 B Z W V X) (node : A → B) (aux_sym_8984 : B → Finset M) :
    AuxStruct302 B (Z × M) W (V ⊕ A) (aux_sym_10363 X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ aux_sym_8984 b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0

end AuxStruct302

def sumProdDef_15 {P₀ J : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y : V → P₀ ⊕ J)
    (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) (x : ∀ v, X v) : ℚ :=
  open Classical in
  ∑ x' : ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x') * S x' else 0

def auxDef_4831 {P₀ J : Type} (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) : Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'

structure AuxNs5882 (P B : Type) [Fintype B] [DecidableEq B] (G : ℝ) where
  val : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    AuxStruct302 B Z W V X → (V → P) → ℝ
  zero : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → P),
    val (0 : AuxStruct302 B Z W V X) y = 0
  res : ∀ {Z W V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z W V X'} (y : V → P), S.AuxNs451 T → S ≠ 0 → val S y ≤ val T y
  step : ∀ {Z W Z' W' V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S : AuxStruct302 B Z' W' V X} {T : AuxStruct302 B Z W V X} (y : V → P), S.AuxNs57 T → S ≠ 0 → val S y ≤ val T y
  mul : ∀ {Z W Z' W' V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V X'} (y : V → P), S ≠ 0 → T ≠ 0 →
    val (S.aux_sym_6806 T) y = val S y + val T y
  push : ∀ {Z W V V' : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h : V → V') {T : AuxStruct302 B Z W V X} (y : V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  aux_sym_10984 : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (AuxStruct302.auxDef_12120 B T) y = 0
  add : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T : AuxStruct302 B Z W V X} (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    Real.exp (val (S + T) y / G) ≤ Real.exp (val S y / G) + Real.exp (val T y / G)

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace AuxNs5882
variable (ψ : AuxNs5882 P B G)

def I (b : B) (pos : A → P) : ℝ := ψ.val (AuxStruct302.auxDef_13948 b A) pos / Real.log 2

def AuxNs652 {P₀ Q : Type} (F : AuxStruct18 Q) (ι : P₀ → Q) (e : P₀ → P) : Prop :=
  ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P₀),
    ψ.val (AuxStruct302.auxDef_12120 B T) (e ∘ y) = F.val (aux_sym_2072 T (ι ∘ y))

def aux_sym_254 {P' : Type} (f : P' → P) : AuxNs5882 P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  aux_sym_10984 T _ h := ψ.aux_sym_10984 T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _

end AuxNs5882

def auxDef_13636 {Q : Type} (F : AuxStruct18 Q) (T : AuxStruct302 B Z W V X) (y : V → Q) (node : A → B) (pos : A → Q) (s : ℝ)
    (r : B → ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] (aux_sym_8984 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ),
    (T.finsetDef_10 node aux_sym_8984).aux_decl_17 u θ ≠ 0 →
    F.val (aux_sym_2072 ((T.finsetDef_10 node aux_sym_8984).aux_decl_17 u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b * Real.log (aux_sym_8984 b).card

end aux_sym_4249.AuxNs65
