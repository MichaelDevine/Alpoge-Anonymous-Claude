import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Mathlib

set_option linter.unusedSectionVars false
namespace AuxNs1944

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
namespace AuxNs374

omit [IsUltrametricDist Ω] in
theorem aux_sym_112 {p q : Ω} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : ‖p * q‖ = 1) : ‖p‖ = 1 := by
  rw [norm_mul] at h
  have := norm_nonneg p
  have := norm_nonneg q
  nlinarith

end AuxNs374

open AuxNs374
end AuxNs1944
