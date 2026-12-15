import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphMem
import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.CoreArithmetic.KConvexMeasureNs1594

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

section
variable {Ω : Type} [Field Ω] (e : AlgebraicNumbers →+* Ω)

theorem core_arithmetic_eq_of_sum_lem_48 (g r l : ℕ) (F : List ℕ → Ω) :
    ∑ m : Fin l → MatrixLinearNs1568 (Fin g) r, F (List.ofFn fun j => primeDef_258 g r (m j)) =
      ((List.range ((r ^ g * r ^ g) ^ l)).map fun j =>
        F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g))).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range
    (fun j => F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g)))]
  refine Fintype.sum_equiv (((Equiv.refl _).arrowCongr (primeDef_258 g r)).trans finFunctionFinEquiv) _ _
    fun m => congrArg F (List.ext_getElem (by simp) fun i a _ => ?_)
  have a' : i < l := by simpa using a
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [← finFunctionFinEquiv_symm_apply_val _ (⟨i, a'⟩ : Fin l)]
  simp

end

end CoreArithmeticNs1650.K

end
