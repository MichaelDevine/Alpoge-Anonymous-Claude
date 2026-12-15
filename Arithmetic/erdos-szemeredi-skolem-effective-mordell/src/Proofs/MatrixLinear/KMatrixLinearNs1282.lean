import Mathlib

namespace CoreArithmeticNs1168.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def MatrixLinearNs1282 (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def artinGaloisDef_132 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def convex_measure_exists_lem_240 (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ artinGaloisDef_132 a.1 + artinGaloisDef_132 a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def polynomial_rings_ne_zero_of_matrix_abs_lem (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = polynomial_rings_ne_zero_of_matrix_abs_lem l

def ComplexAnalyticNs154 (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * f (convex_measure_exists_lem_240 Ω a)

noncomputable def mvpoly_poly_eq_lem_4 (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def matrixLinearDef_20 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def CoreArithmeticNs1748 (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) * matrixLinearDef_20 Ω (convex_measure_exists_lem_240 Ω a)

abbrev MatrixLinearNs1568 (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def IsConvexMeasureExistsPred2 {m : ℕ} (b : MatrixLinearNs1568 n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def suppCoeffDef (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : MatrixLinearNs1568 n m) : ℂ :=
  mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) ((m : ℝ) • a)

noncomputable def abelianHeightsDef_556 (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : MatrixLinearNs1568 n m) : ℂ :=
  ex (artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).1 ⬝ᵥ (convex_measure_exists_lem_240 Ω (IsConvexMeasureExistsPred2 b) + (2 * m : ℂ) • z)) * matrixLinearDef_20 Ω ((m : ℂ) • z + convex_measure_exists_lem_240 Ω (IsConvexMeasureExistsPred2 b))

def MatrixLinearNs1672 (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end CoreArithmeticNs1168.K
