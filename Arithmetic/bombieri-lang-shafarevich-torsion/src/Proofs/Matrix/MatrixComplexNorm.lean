import Proofs.Matrix.MatrixDetTrace13

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def matrixDef_141 (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def matrixComplexDef_105 (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def matrixComplexSumDef_3 (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def AuxNs4698 (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * matrixComplexDef_105 Ω x

def AuxNs4801 (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def matrixComplexDef_50 (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (aux_sym_822 x ⬝ᵥ Ω *ᵥ aux_sym_822 x + 2 * (aux_sym_822 x ⬝ᵥ aux_sym_822 s))

noncomputable def matrixComplexSumDef_6 (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * matrixComplexDef_50 Ω s fun i => v i + N * n i

noncomputable def auxDef_249 (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_822 a.2)) * matrixComplexSumDef_6 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def matrixDef_125 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure AuxNs6529 (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure AuxNs143 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  fld_385 : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  aux_sym_6074 : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : AuxNs6529 (Ω.map im)

def aux_sym_5756 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end AuxNs4304
