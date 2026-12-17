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
import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.Matrix.MatrixRingHomAlgHomMem
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Matrix.MatrixMod15

set_option linter.unusedSectionVars false
open Matrix AuxNs2092.K aux_sym_1701 AuxNs1944 aux_sym_1701.MvpolyMatrixNs4 Polynomial
noncomputable section
namespace aux_sym_4240.K.aux_sym_11009

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : aux_sym_9092 (Fin g) → k}
  {φ : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g))} (h : aux_sym_4644 E θ) (t : (2 : k) ≠ 0) (s : AuxNs2836 2 θ) (r : AuxNs5902 E)
include h t s r

theorem inj (z : (N : k) ≠ 0) {b b' : aux_sym_9092 (Fin g)} (o : N • ((b : aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)) - b') = 0) {c : k}
    (e : aux_sym_10744 4 E θ b = c • aux_sym_10744 4 E θ b') : (b : aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)) = b' := by
  obtain ⟨d, e⟩ := aux_sym_2950.T.MvpolyMatrixNs21.aux_eq_lem_13525 (aux_sym_2950.T.aux_lem_13437 h.aux_sym_2332 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (aux_sym_2950.T.mem_of_prime_lem_83 h.aux_sym_2332 Nat.prime_two t s r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end aux_sym_4240.K.aux_sym_11009

end
