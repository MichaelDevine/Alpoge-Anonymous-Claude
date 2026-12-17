import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs26

variable {N n R : ℕ}

def aux_sym_313 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → AuxStruct22 N) (X : ℂ → AuxStruct22 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)

def mvpolyMatrixComplexDef_7 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (y : AuxStruct22 N) : Matrix (Fin R) (Fin R) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (aux_sym_1914 y : ℂ)) (c i j)

def mvpolyComplexDef_12 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (L : ℂ → Fin (n + 1) → AuxStruct22 N) (X : ℂ → AuxStruct22 N) (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((aux_sym_313 σ L X z).conjTranspose * mvpolyMatrixComplexDef_7 c (X z) * aux_sym_313 σ L X z) a b

def aux_sym_5633 (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → AuxStruct22 N) (z : ℂ) (j : Fin n) : AuxStruct22 N :=
  ∑ a, U z j a • B z a

end aux_sym_5167.AuxNs5459.MeasureMvpolyNs26
