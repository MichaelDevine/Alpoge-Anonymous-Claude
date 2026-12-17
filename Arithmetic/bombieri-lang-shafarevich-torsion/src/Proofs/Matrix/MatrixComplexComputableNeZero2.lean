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
import Proofs.Matrix.MatrixLinearMapRingHomEq2
import Proofs.MvPolynomial.MvpolyMatrixFinrank12

open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

theorem aux_decl_3 : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), aux_sym_4990 Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : aux_sym_6119 (Fin g) (R g), σ (aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) / c) = aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, aux_sym_2950.aux_decl_536 (fun t : ℚ => ex t) (fun a => aux_sym_4578 Ω (aux_sym_152 a) / c) σ N U ∧
        ∀ l ∈ aux_sym_1701.AuxStruct291 (Fin g), ∃ l' ∈ aux_sym_1701.AuxStruct291 (Fin g), U l = l + 32 • l' :=
  matrix_complex_ne_zero_of_ring_hom_lem (ring_hom_complex_ne_zero_lem.imp fun _ h g r => h.2 g r ℂ)

end aux_sym_4240.K.aux_sym_2504

end
