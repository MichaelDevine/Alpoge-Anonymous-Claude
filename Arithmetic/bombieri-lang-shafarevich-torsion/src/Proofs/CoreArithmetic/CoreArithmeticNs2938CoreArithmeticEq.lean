import Proofs.CoreArithmetic.CoreArithmeticUnitPart41
import Proofs.CoreArithmetic.CoreArithmeticNs3620PolynomialRingsChain
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.ArtinGalois.CoreArithmeticNs2384ArtinGalois258
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace MatrixLinearNs730.W.CoreArithmeticNs2938

open ArtinGaloisNs790 SchemesCurvesNs36 Filter
variable {K : AlgClosureLoc10} {M X : Type} [AddCommGroup M] {F : Set AlgebraicNumbers} {U V : Subgroup (CoreArithmeticNs92 K)} {S : Finset AlgebraicNumbers}
  {g g' h h' : CoreArithmeticNs92 K}

theorem core_arithmetic_eq_lem_16470 (z : AlgebraicNumbers) : (Set.range fun g : CoreArithmeticNs92 K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite AlgebraicNumbers).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : AlgebraicNumbers →+* AlgebraicNumbers).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end MatrixLinearNs730.W.CoreArithmeticNs2938
