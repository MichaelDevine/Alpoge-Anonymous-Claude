module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28

variable {d : ℕ}

def coreArithmeticDef_812 (x : Fin d → ℤ) : ℤ := x ⬝ᵥ x

def coreArithmeticDef_150 (x : Fin d → ℤ) : ℤ := Finset.univ.gcd x

def coreArithmeticDef_130 (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / coreArithmeticDef_150 x

def coreArithmeticDef_496 (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun x => coreArithmeticDef_812 x = n

def normSumDef_2 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := ∑ x ∈ coreArithmeticDef_496 d n, ‖a x‖ ^ 2

open Classical in
def coreArithmeticDef_2580 (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ x₁ ∈ coreArithmeticDef_496 d n, ∑ x₂ ∈ coreArithmeticDef_496 d n, ∑ x₃ ∈ coreArithmeticDef_496 d n, ∑ x₄ ∈ coreArithmeticDef_496 d n,
    if R x₁ x₂ x₃ x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0

def derivIntegralDef (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := coreArithmeticDef_2580 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄) a

def IsCoreArithmeticNeZeroPred10 (u v w : Fin d → ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ coreArithmeticDef_812 (coreArithmeticDef_130 v) ≤ coreArithmeticDef_812 (coreArithmeticDef_130 u) ∧
    coreArithmeticDef_812 (coreArithmeticDef_130 w) ≤ coreArithmeticDef_812 (coreArithmeticDef_130 u)

end Arithmetic2.TorusFourierNs28
