module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785

variable {d : ℕ}

def aux_sym_3072 (x : Fin d → ℤ) : ℤ := x ⬝ᵥ x

def aux_sym_552 (x : Fin d → ℤ) : ℤ := Finset.univ.gcd x

def aux_sym_497 (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / aux_sym_552 x

def finsetDef_77 (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun x => aux_sym_3072 x = n

def complexNormSumDef_2 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := ∑ x ∈ finsetDef_77 d n, ‖a x‖ ^ 2

open Classical in
def complexNormSumDef_9 (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ x₁ ∈ finsetDef_77 d n, ∑ x₂ ∈ finsetDef_77 d n, ∑ x₃ ∈ finsetDef_77 d n, ∑ x₄ ∈ finsetDef_77 d n,
    if R x₁ x₂ x₃ x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0

def aux_sym_1195 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := complexNormSumDef_9 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄) a

def auxDef_4045 (u v w : Fin d → ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ aux_sym_3072 (aux_sym_497 v) ≤ aux_sym_3072 (aux_sym_497 u) ∧
    aux_sym_3072 (aux_sym_497 w) ≤ aux_sym_3072 (aux_sym_497 u)

end aux_sym_5167.AuxNs6785
