import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Complex.RingHomComplexEq
import Proofs.Matrix.MatrixSubmoduleLinearMapEq9

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K AuxNs1944
noncomputable section
namespace aux_sym_4240.K

theorem eq_of_ring_hom_complex_lem_32 (e : aux_sym_4014 →+* ℂ) : ∃ E : ℚ → aux_sym_4014, ∀ t, e (E t) = ex t := by
  choose E hE using fun t : ℚ => eq_of_ring_hom_complex_lem_95 e (aux_sym_6445.aux_lem_23223 t)
  exact ⟨E, hE⟩

end aux_sym_4240.K

end
