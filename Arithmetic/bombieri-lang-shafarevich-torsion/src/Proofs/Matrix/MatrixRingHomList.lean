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
import Proofs.NumberField.NumberFieldMatrixLinearMapMem
import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Matrix.MatrixMod15

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

section
variable {Ω : Type} [Field Ω] (e : aux_sym_4014 →+* Ω)

theorem list_sum_lem_2 (g r l : ℕ) (F : List ℕ → Ω) :
    ∑ m : Fin l → aux_sym_6119 (Fin g) r, F (List.ofFn fun j => aux_sym_9982 g r (m j)) =
      ((List.range ((r ^ g * r ^ g) ^ l)).map fun j =>
        F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g))).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range
    (fun j => F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g)))]
  refine Fintype.sum_equiv (((Equiv.refl _).arrowCongr (aux_sym_9982 g r)).trans finFunctionFinEquiv) _ _
    fun m => congrArg F (List.ext_getElem (by simp) fun i a _ => ?_)
  have a' : i < l := by simpa using a
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [← finFunctionFinEquiv_symm_apply_val _ (⟨i, a'⟩ : Fin l)]
  simp

end

end aux_sym_4240.K

end
