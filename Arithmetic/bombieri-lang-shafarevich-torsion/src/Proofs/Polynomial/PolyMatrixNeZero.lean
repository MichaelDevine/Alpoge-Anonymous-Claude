import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.Matrix.MatrixLinearMapFinsetEq

set_option linter.unusedSectionVars false
open Matrix AuxNs2092.K aux_sym_1701 AuxNs1944 aux_sym_1701.MvpolyMatrixNs4 Polynomial
noncomputable section
namespace aux_sym_4240.K.aux_sym_11009

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : aux_sym_9092 n → k}
  {u u' φ : AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)} {m m' q : ℕ}
variable (h : aux_sym_4644 E θ) (t : (2 : k) ≠ 0) (s : AuxNs2836 2 θ)
include h
include s

theorem aux_ne_zero_lem_51 (a : aux_sym_9092 n) : ∃ i, aux_sym_10744 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := aux_eq_lem_2046 E (aux_mem_lem_2524 m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.aux_sym_2332 (4 • a)).symm.trans_ne (mul_ne_zero (aux_ne_zero_lem_626 h.aux_sym_2332 _) o))⟩

include t
end aux_sym_4240.K.aux_sym_11009

end
