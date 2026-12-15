module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def absDef_250 (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def matrixZmodDef_18 (i : ℕ) : ℕ := i / 3 + 1

def CoreArithmeticNs2188 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (matrixZmodDef_18 i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ matrixZmodMatrixDef_16 X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def matrixSumZmodDef_6 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (CoreArithmeticNs2188 ψ i), Finsupp.single (matrixZmodDef_18 i, X) 1

noncomputable def matrixZmodDef_12 (h_mem_hyp_434 h_eq_zero_hyp_44 : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else h_mem_hyp_434 (matrixZmodDef_18 i)) + (if i % 3 = 0 then 0 else h_eq_zero_hyp_44 (matrixZmodDef_18 i))

open Classical in
noncomputable def matrixDetSumDef (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ matrixZmodMatrixDef_16 X ψ = 0),
      Finsupp.single (0, X) 1 + q • Finsupp.single (0, 0) 1

noncomputable def matrixSumZmodDef_4 (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  matrixDetSumDef q ψ + ∑ i ∈ Finset.range n, w' i • matrixSumZmodDef_6 ψ i

end Corollaries
