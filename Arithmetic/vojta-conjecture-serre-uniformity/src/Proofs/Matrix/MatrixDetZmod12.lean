module
public import Proofs.MvPolynomial.MvpolyPolyMatrix126

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def aux_decl_666 (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def auxDef_11728 (i : ℕ) : ℕ := i / 3 + 1

def AuxNs3722 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (auxDef_11728 i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ matrixTraceZmodDef_2 X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def matrixZmodFinsetDef_6 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (AuxNs3722 ψ i), Finsupp.single (auxDef_11728 i, X) 1

noncomputable def auxDef_8802 (h_step_5050 h_step_17928 : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else h_step_5050 (auxDef_11728 i)) + (if i % 3 = 0 then 0 else h_step_17928 (auxDef_11728 i))

open Classical in
noncomputable def matrixDetZmodDef_4 (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ matrixTraceZmodDef_2 X ψ = 0),
      Finsupp.single (0, X) 1 + q • Finsupp.single (0, 0) 1

noncomputable def auxDef_10545 (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  matrixDetZmodDef_4 q ψ + ∑ i ∈ Finset.range n, w' i • matrixZmodFinsetDef_6 ψ i

end AuxNs3019
