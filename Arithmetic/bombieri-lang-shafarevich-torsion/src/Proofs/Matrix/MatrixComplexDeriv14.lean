import Mathlib

namespace AuxNs2092.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) : Type := (n → ℝ) × (n → ℝ)

def aux_sym_4990 (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def ex (t : ℂ) : ℂ := exp (Real.pi * I * t)

def aux_sym_822 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def aux_sym_5201 (Ω : Matrix n n ℂ) (a : V n) : n → ℂ := Ω *ᵥ aux_sym_822 a.1 + aux_sym_822 a.2

def sym (a b : V n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def aux_sym_5846 (l : (n → ℤ) × (n → ℤ)) : V n := (fun i => l.1 i, fun i => l.2 i)

def IsRat (a : V n) : Prop := ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = aux_sym_5846 l

def aux_sym_8435 (Ω : Matrix n n ℂ) (k : ℝ) (F : V n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a, F a = ex (k * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * f (aux_sym_5201 Ω a)

noncomputable def aux_sym_79 (k : ℝ) (b : V n) (F : V n → ℂ) (a : V n) : ℂ := ex (k * sym b a) * F (a + b)

noncomputable def aux_sym_153 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def aux_sym_4578 (Ω : Matrix n n ℂ) (a : V n) : ℂ :=
  ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a) * aux_sym_153 Ω (aux_sym_5201 Ω a)

abbrev aux_sym_6119 (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

noncomputable def aux_sym_283 {m : ℕ} (b : aux_sym_6119 n m) : V n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def aux_sym_317 (m : ℕ) (Ω : Matrix n n ℂ) (a : V n) (b : aux_sym_6119 n m) : ℂ :=
  aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) ((m : ℝ) • a)

noncomputable def aux_sym_7047 (m : ℕ) (Ω : Matrix n n ℂ) (z : n → ℂ) (b : aux_sym_6119 n m) : ℂ :=
  ex (aux_sym_822 (aux_sym_283 b).1 ⬝ᵥ (aux_sym_5201 Ω (aux_sym_283 b) + (2 * m : ℂ) • z)) * aux_sym_153 Ω ((m : ℂ) • z + aux_sym_5201 Ω (aux_sym_283 b))

def AuxNs4146 (F : V n → ℂ) : Prop :=
  ∃ c : ℂ, ∀ a, IsRat a → ∃ x : ℂ, IsAlgebraic ℚ x ∧ F a = c * x

end AuxNs2092.K
