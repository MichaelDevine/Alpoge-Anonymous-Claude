import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26

noncomputable section

namespace aux_sym_5167.AuxNs5459.MvpolyComplexNs5

open MeasureMvpolyNs26

variable {N R : ℕ}

def complexDef_585 (y : AuxStruct22 N) (l : Fin N) : AuxStruct22 N :=
  fun k => (if l = k then 1 else 0) - y l * star (y k) / (aux_sym_1914 y : ℂ)

def aux_sym_257 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (y : AuxStruct22 N) : ℝ :=
  (∑ l, aux_sym_1413 (mvpolyMatrixComplexDef_7 c y) fun i => complexDef_585 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k)) / aux_sym_1914 y

end aux_sym_5167.AuxNs5459.MvpolyComplexNs5
