import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureMvpolyMatrix26

noncomputable section

namespace aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs41

open aux_sym_5167.AuxNs5459.MeasureMvpolyNs26

variable {N n R P : ℕ}

def aux_sym_313 (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → AuxStruct22 P) (X : ℂ → AuxStruct22 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (value i l)

def mvpolyComplexDef_12 (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (h : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (L : ℂ → Fin (n + 1) → AuxStruct22 P) (X : ℂ → AuxStruct22 N)
    (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((aux_sym_313 value L X z).conjTranspose * mvpolyMatrixComplexDef_7 h (X z) * aux_sym_313 value L X z) a b

def auxDef_4436 (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → AuxStruct22 R) (z : ℂ) (j : Fin n) : AuxStruct22 R :=
  ∑ a, U z j a • c z a

end aux_sym_5167.AuxNs5459.AuxNs376.MvpolyMatrixNs41
