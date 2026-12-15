module

public import Proofs.CoreArithmetic.PlacedTensorLiouvillePolySumProdPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

@[reducible] def matrix_linear_mem_lem_2650 (X : V → Type) (Y : A → Type) : V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a

instance (X : V → Type) (Y : A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)] : ∀ p, Fintype (matrix_linear_mem_lem_2650 X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))

abbrev ConvexMeasureNs1988 (B Z W V : Type) (X : V → Type) : Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ

namespace ConvexMeasureNs1988

def coreArithmeticDef_2494 (B : Type) (T : (∀ v, X v) → ℚ) : ConvexMeasureNs1988 B Unit Unit V X := fun _ _ => T

def tensorKronecker (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z' W' V X') : ConvexMeasureNs1988 B (Z × Z') (W × W') V fun v => X v × X' v := fun z w =>
  PlacedTensorLiouville.tensorKronecker (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

def tensorPower (n : ℕ) (T : ConvexMeasureNs1988 B Z W V X) : ConvexMeasureNs1988 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i

def push (h : V → V') (T : ConvexMeasureNs1988 B Z W V X) : ConvexMeasureNs1988 B Z W V' fun _ => ∀ v, X v :=
  fun z w => PlacedTensorLiouville.push h (T z w)

def TensorRestricts [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z W V X') : Prop :=
  ∃ L : ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = tensorLiouvilleDef_120 L (T z w) x

def CoreArithmeticNs24 [Fintype B] [DecidableEq B] [Fintype Z] (S : ConvexMeasureNs1988 B Z' W' V X) (T : ConvexMeasureNs1988 B Z W V X) : Prop :=
  ∃ (f : B → Z → Z') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

def abelian_heights_le_lem [Fintype B] [DecidableEq B] [Fintype Z] (T : ConvexMeasureNs1988 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ z : B → Z, (∏ b, θ b (z b)) * T z (fun b => u b (z b)) x

def coreArithmeticDef_24 [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T : ConvexMeasureNs1988 B Z W V X) (node : A → B)
    (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => Z × W) p) : ℚ :=
  open Classical in
  ∑ z : B → Z, ∑ w : B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0

def IsCoreArithmeticNePred26 (b : B) (A : Type) : ConvexMeasureNs1988 B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0

def coreArithmeticDef_88 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M) :
    ConvexMeasureNs1988 B (Z × M) W (V ⊕ A) (matrix_linear_mem_lem_2650 X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ MatrixLinearNs2340 b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0

end ConvexMeasureNs1988

def coreArithmeticDef_2140 {P₀ J : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y : V → P₀ ⊕ J)
    (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) (x : ∀ v, X v) : ℚ :=
  open Classical in
  ∑ x' : ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x') * S x' else 0

def IsCoreArithmeticEqPred1020 {P₀ J : Type} (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) : Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'

structure TensorLiouvilleExtNs (P B : Type) [Fintype B] [DecidableEq B] (G : ℝ) where
  val : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    ConvexMeasureNs1988 B Z W V X → (V → P) → ℝ
  zero : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → P),
    val (0 : ConvexMeasureNs1988 B Z W V X) y = 0
  res : ∀ {Z W V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z W V X'} (y : V → P), S.TensorRestricts T → S ≠ 0 → val S y ≤ val T y
  step : ∀ {Z W Z' W' V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S : ConvexMeasureNs1988 B Z' W' V X} {T : ConvexMeasureNs1988 B Z W V X} (y : V → P), S.CoreArithmeticNs24 T → S ≠ 0 → val S y ≤ val T y
  mul : ∀ {Z W Z' W' V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V X'} (y : V → P), S ≠ 0 → T ≠ 0 →
    val (S.tensorKronecker T) y = val S y + val T y
  push : ∀ {Z W V V' : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h : V → V') {T : ConvexMeasureNs1988 B Z W V X} (y : V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  matrix_linear_prop_lem_2592 : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y = 0
  add : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T : ConvexMeasureNs1988 B Z W V X} (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    Real.exp (val (S + T) y / G) ≤ Real.exp (val S y / G) + Real.exp (val T y / G)

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace TensorLiouvilleExtNs
variable (ψ : TensorLiouvilleExtNs P B G)

def I (b : B) (pos : A → P) : ℝ := ψ.val (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b A) pos / Real.log 2

def SchemesCurvesNs66 {P₀ Q : Type} (F : LogPlacedTensorCost Q) (ι : P₀ → Q) (e : P₀ → P) : Prop :=
  ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P₀),
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) (e ∘ y) = F.val (core_arithmetic_eq_lem_4396 T (ι ∘ y))

def tensorLiouvilleDef_10 {P' : Type} (f : P' → P) : TensorLiouvilleExtNs P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  matrix_linear_prop_lem_2592 T _ h := ψ.matrix_linear_prop_lem_2592 T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _

end TensorLiouvilleExtNs

def IsCoreArithmeticPropPred92 {Q : Type} (F : LogPlacedTensorCost Q) (T : ConvexMeasureNs1988 B Z W V X) (y : V → Q) (node : A → B) (pos : A → Q) (s : ℝ)
    (r : B → ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] (MatrixLinearNs2340 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ),
    (T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ ≠ 0 →
    F.val (core_arithmetic_eq_lem_4396 ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b * Real.log (MatrixLinearNs2340 b).card

end PlacedTensorLiouville.LiouvilleMeasureExtraction
