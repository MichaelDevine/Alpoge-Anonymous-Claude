import Proofs.CoreArithmetic.CoreArithmeticNs2522DetMatrix

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def matrixMatrixDef_124 (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def matrixMatrixDef_162 (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def matrixSumMatrixDef_2 (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def WittSubspaceWeightNs2 (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * matrixMatrixDef_162 Ω x

def ConvexMeasureNs1542 (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def matrixMatrixDef_96 (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (artinGaloisDef_132 x ⬝ᵥ Ω *ᵥ artinGaloisDef_132 x + 2 * (artinGaloisDef_132 x ⬝ᵥ artinGaloisDef_132 s))

noncomputable def matrixSumMatrixDef_6 (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * matrixMatrixDef_96 Ω s fun i => v i + N * n i

noncomputable def matrixMatrixDef_18 (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(artinGaloisDef_132 a.1 ⬝ᵥ artinGaloisDef_132 a.2)) * matrixSumMatrixDef_6 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def matrixMatrixDef_112 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure MatrixLinearNs2778 (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure CombinatoricsGraphNs10 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  abs_le_fld_4 : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  core_arithmetic_ne_zero_lem_442 : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : MatrixLinearNs2778 (Ω.map im)

def coreArithmeticDef_1530 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end CoreArithmeticNs2522
