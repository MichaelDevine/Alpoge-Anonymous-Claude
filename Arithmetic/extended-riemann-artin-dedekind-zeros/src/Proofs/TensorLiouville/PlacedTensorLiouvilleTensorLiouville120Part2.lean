module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y : V → Type}

def tensorLiouvilleDef_120 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * T y

def TensorRestricts [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, ∀ x, S x = tensorLiouvilleDef_120 A T x

def CoreArithmeticNs1646 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℤ, ∀ x, S x = tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) T x

def tensorKronecker (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ :=
  S (fun v => (z v).1) * T fun v => (z v).2

def sum_eq_lem_390 {ι : Type} [Fintype ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, ∀ i, X i v) : ℚ :=
  ∏ i, T i fun v => z v i

def tensorPower (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ :=
  ∏ i, T fun v => z v i

def push (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ :=
  T fun v => z (h v) v

def core_arithmetic_prop_lem_1934 {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

def val_iff_lem_392 {A : Type} (u : V) (G : A → (∀ v, X v) → ℚ) (z : ∀ v, X v × A) : ℚ :=
  G (z u).2 fun v => (z v).1

def Integral (T : (∀ v, X v) → ℚ) : Prop := ∀ x, ∃ n : ℤ, T x = n

def IsTensorLiouvillePropPred8 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ :=
  tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) T

def TensorLiouvilleNs62 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (A : Fin J → ∀ v, X v → Y v → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ),
    ∀ x, |θ * S x - ∑ j, (IsTensorLiouvillePropPred8 (A j) T x : ℝ) / 2 ^ h j - Z x| ≤ acc

structure TensorLiouvilleNs156 where
  mem : Set (ℝ → ℝ)
  const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem
  max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C
  lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1,
    K * f (K * C) + K * C ≤ h C

def TensorLiouvilleNs156.tensorLiouvilleDef_2 : TensorLiouvilleNs156 where
  mem := Set.univ
  const _ := trivial
  max f _ g _ :=
    ⟨fun C => Max.max (f C) (g C), trivial, fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _ := ⟨fun C => K * f (K * C) + K * C, trivial, fun _ _ => le_rfl⟩

def TensorLiouvilleNs156.tensorLiouvilleDef_146 (A : ℕ) (hA : 1 ≤ A) : TensorLiouvilleNs156 where
  mem := {f | ∃ n₀ : ℝ, ∀ C ≥ 1, f C ≤ n₀ * C ^ A}
  const n₀ := ⟨|n₀|, fun C hC =>
    (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max := by
    rintro f ⟨a, ha⟩ g ⟨b, hb⟩
    refine ⟨fun C => Max.max a b * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have hp : 0 ≤ C ^ A := by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin := by
    rintro f ⟨a, ha⟩ K hK
    refine ⟨fun C => (K * (a * K ^ A) + K) * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left
      (ha (K * C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2 := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hC (by omega : A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K * (a * K ^ A) + K) * C ^ A
    linarith

def CoreArithmeticNs2010 (O : TensorLiouvilleNs156) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
    ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      TensorLiouvilleNs62 θ (Real.exp (-C * n)) J (tensorPower n S) (tensorPower n T)

def CoreArithmeticNs682 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    Prop :=
  ∀ x, ∀ i ≤ e, (∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * Polynomial.C (T z)).coeff i =
    if i = e then S x else 0

structure CoreArithmeticNs444 (P : Type) : Type 1 where
  V : Type
  X : V → Type
  [val_fld_646 : Fintype V]
  [val_fld_830 : DecidableEq V]
  [prop_fld_1054 : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → P

attribute [instance] CoreArithmeticNs444.val_fld_646 CoreArithmeticNs444.val_fld_830 CoreArithmeticNs444.prop_fld_1054

abbrev core_arithmetic_eq_lem_4396 {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P) : CoreArithmeticNs444 P :=
  ⟨V, X, T, y⟩

noncomputable def CoreArithmeticNs444.logCardSumDef {P : Type} (x : CoreArithmeticNs444 P) : ℝ :=
  ∑ v, Real.log (Fintype.card (x.X v))

def CoreArithmeticNs444.CoreArithmeticNs948 {P : Type} (x : CoreArithmeticNs444 P) (N : ℝ) : Prop :=
  ∃ A : ∀ v, Finset (x.X v), (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧
    ∑ v, Real.log (A v).card ≤ N

structure LogPlacedTensorCost (P : Type) where
  val : CoreArithmeticNs444 P → ℝ
  zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (y : V → P), val (core_arithmetic_eq_lem_4396 (0 : (∀ v, X v) → ℚ) y) = 0
  mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), TensorRestricts S T →
    S ≠ 0 → val (core_arithmetic_eq_lem_4396 S y) ≤ val (core_arithmetic_eq_lem_4396 T y)
  mul : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 →
    val (core_arithmetic_eq_lem_4396 (tensorKronecker S T) y) = val (core_arithmetic_eq_lem_4396 S y) + val (core_arithmetic_eq_lem_4396 T y)
  push : ∀ {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P),
    T ≠ 0 → val (core_arithmetic_eq_lem_4396 (push h T) y) = val (core_arithmetic_eq_lem_4396 T (y ∘ h))
  add : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (S T : (∀ v, X v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    val (core_arithmetic_eq_lem_4396 (S + T) y) ≤ max (val (core_arithmetic_eq_lem_4396 S y)) (val (core_arithmetic_eq_lem_4396 T y)) +
      val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)) y)
  matrix_linear_prop_lem_2592 : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (y : V → P), (∀ u v, y u = y v) → val (core_arithmetic_eq_lem_4396 T y) = 0

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

noncomputable def g [Fintype V] [DecidableEq V] (y : V → P) : ℝ :=
  F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)) y) / Real.log 2

noncomputable def d (p q : P) : ℝ := F.g ![p, q]

def TensorLiouvilleNs16 (O : TensorLiouvilleNs156) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), Integral S →
    Integral T → S ≠ 0 → T ≠ 0 → CoreArithmeticNs2010 O S T → F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.val (core_arithmetic_eq_lem_4396 T y)

abbrev IsTensorLiouvilleEqPred18 : Prop := F.TensorLiouvilleNs16 TensorLiouvilleNs156.tensorLiouvilleDef_2

def Below (F G : LogPlacedTensorCost P) : Prop := ∀ x, F.val x ≤ G.val x

end LogPlacedTensorCost

structure ConvexMeasureNs1390 (P : Type) extends LogPlacedTensorCost P where
  polynomial_rings_eq_lem_2166 : P → P → ℝ → P
  prop_fld_1826 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, toLogPlacedTensorCost.d p (polynomial_rings_eq_lem_2166 p q r) = r * toLogPlacedTensorCost.d p q ∧
    toLogPlacedTensorCost.d (polynomial_rings_eq_lem_2166 p q r) q = (1 - r) * toLogPlacedTensorCost.d p q

def HasStrictFourCycleDiagonalCost (O : TensorLiouvilleNs156) : Prop :=
  ∃ F : LogPlacedTensorCost (Fin 4), F.TensorLiouvilleNs16 O ∧
    max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

end PlacedTensorLiouville
