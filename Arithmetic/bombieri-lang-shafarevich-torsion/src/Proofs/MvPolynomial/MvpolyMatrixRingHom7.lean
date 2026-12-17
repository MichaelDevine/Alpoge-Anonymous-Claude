import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixLinearMap2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.MvPolynomial.MvpolyMatrixRingHomDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K aux_sym_1701 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}
namespace aux_sym_4814

section
open MvPolynomial MvpolyMatrixNs4

end

open aux_sym_6445

end aux_sym_4814

open aux_sym_4814

theorem aux_lem_13437 {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : aux_sym_9092 (Fin g) → k} (h : AuxNs5024 r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : AuxNs2836 r θ) : MvpolyEvalProdStruct2 r (aux_sym_10744 (r ^ 2) E θ) := aux_lem_8369 h hr h₀ hs

end aux_sym_2950.T
