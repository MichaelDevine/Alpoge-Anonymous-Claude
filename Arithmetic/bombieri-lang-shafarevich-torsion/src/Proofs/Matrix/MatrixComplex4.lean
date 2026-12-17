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
import Proofs.Matrix.MatrixComplexDeriv14

namespace aux_sym_2950.T

open Complex Matrix AuxNs2092.K

abbrev aux_sym_5670 := V (Fin 2)

abbrev AuxNs358 := Matrix (Fin 2) (Fin 2) ℂ

def aux_sym_9748 : Fin 6 → aux_sym_6119 (Fin 2) 2 := ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]),
  (![0, 1], ![1, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

noncomputable def aux_sym_260 (i : Fin 6) : aux_sym_5670 := aux_sym_283 (aux_sym_9748 i)

noncomputable def aux_sym_273 (Ω : AuxNs358) (i : Fin 6) (a : aux_sym_5670) : ℂ := aux_sym_4578 Ω (a + aux_sym_260 i) * aux_sym_4578 Ω (a - aux_sym_260 i)

end aux_sym_2950.T
