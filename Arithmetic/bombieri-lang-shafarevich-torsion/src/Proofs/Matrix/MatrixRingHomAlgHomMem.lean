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
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq9

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K aux_sym_1701 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}

theorem mem_of_prime_lem_83 {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : aux_sym_9092 (Fin g) → k} (h : AuxNs5024 r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : AuxNs2836 r θ) (he : AuxNs5902 E) {a : aux_sym_9092 (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ AuxStruct291 _) {c : k}
    (hc : aux_sym_10744 (r ^ 2) E θ a = c • aux_sym_10744 (r ^ 2) E θ 0) : a ∈ AuxStruct291 _ :=
  MvpolyMatrixNs21.inj h hr h₀ hs he hm ha hc

end aux_sym_2950.T
