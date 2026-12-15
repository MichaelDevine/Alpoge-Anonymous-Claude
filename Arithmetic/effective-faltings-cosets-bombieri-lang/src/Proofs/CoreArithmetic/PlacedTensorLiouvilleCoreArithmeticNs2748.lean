module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

abbrev CoreArithmeticNs2748 := Fin 2 × Bool
abbrev ConvexMeasureIncNs (g : ℕ) := Fin 2 → Fin g
abbrev ConvexMeasureIndexNs2 (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev TensorLiouvilleTellNs (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def coreArithmeticDef_1676 (s : ConvexMeasureIncNs g) (l : CoreArithmeticNs2748) : ConvexMeasureIndexNs2 g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def coreArithmeticDef_58 (e : TensorLiouvilleTellNs g) : ConvexMeasureIndexNs2 g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def coreArithmeticDef_1280 (Q : Type) [DecidableEq Q] (z : CoreArithmeticNs2748 → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def polynomial_rings_exists_of_prime_lem (g : ℕ) (Q : Type) [DecidableEq Q] (x : TensorLiouvilleTellNs g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def sum_prod_eq_of_mvpoly_poly_lem [Fintype Q] [DecidableEq Q] (B : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (x : TensorLiouvilleTellNs g → Q) : ℚ :=
  ∑ e : ConvexMeasureIndexNs2 g → Q, if ∀ p, e (coreArithmeticDef_58 p) = x p then ∏ s, B s fun l => e (coreArithmeticDef_1676 s l) else 0

def IsSumProdMemPred2 (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : CoreArithmeticNs2748 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def IsCombinatoricsGraphLtPred14 (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : CoreArithmeticNs2748 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev CoreArithmeticNs2632 (g k : ℕ) := ConvexMeasureIncNs g → Fin 3 → Fin (k + 1)

def core_arithmetic_prop_of_matrix_lem [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (τ : CoreArithmeticNs2632 g k) : (TensorLiouvilleTellNs g → Fin k → Q) → ℚ :=
  sum_prod_eq_of_mvpoly_poly_lem fun s => IsSumProdMemPred2 L k fun c => τ s c

def abs_le_lem_984 (g k j A A' : ℕ) : Finset (Fin j → CoreArithmeticNs2632 g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure MatrixLinearNs30 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = coreArithmeticDef_1280 Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def coreArithmeticDef_2716 (s : ConvexMeasureIncNs g) : EuclideanPlaneR2 := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def coreArithmeticDef_466 (e : ConvexMeasureIndexNs2 g) : EuclideanPlaneR2 :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev CoreArithmeticNs2422 (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def coreArithmeticDef_968 {m : ℕ} (p : CoreArithmeticNs2422 m) : EuclideanPlaneR2 := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def IsMatrixCoeffMatrixEqZeroPred (m : ℕ) (a b : Bool) : CoreArithmeticNs2422 m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : ConvexMeasureIncNs (2 * m)) (l : CoreArithmeticNs2748) : CoreArithmeticNs2422 m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def coreArithmeticDef_1678 {m : ℕ} (e : TensorLiouvilleTellNs (2 * m)) : CoreArithmeticNs2422 m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def abelianHeightsDef_4 {a h : ℕ} (s : ConvexMeasureIncNs (a * h)) : ConvexMeasureIncNs a := fun i => (s i).divNat

def matrix_linear_exists_lem_612 {a h : ℕ} (e : TensorLiouvilleTellNs (a * h)) : TensorLiouvilleTellNs a := (e.1, e.2.1, e.2.2.divNat)

def IsCoreArithmeticNePred {m : ℕ} (d : CoreArithmeticNs2422 m → CoreArithmeticNs2422 m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (IsMatrixCoeffMatrixEqZeroPred m a b, IsMatrixCoeffMatrixEqZeroPred m (!a) (!b))) → d p q ≤ dist (coreArithmeticDef_968 p) (coreArithmeticDef_968 q)

def coreArithmeticDef_1420 {m : ℕ} (d : CoreArithmeticNs2422 m → CoreArithmeticNs2422 m → ℝ) : ℝ :=
  d (IsMatrixCoeffMatrixEqZeroPred m true true) (IsMatrixCoeffMatrixEqZeroPred m false false) + d (IsMatrixCoeffMatrixEqZeroPred m true false) (IsMatrixCoeffMatrixEqZeroPred m false true)

end CoreArithmeticNs552

end PlacedTensorLiouville
