import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs1078Sum536
import Proofs.LinearRecurrence.LinearRecurrenceNs40CoeffAbsEq
import Proofs.SchemesCurves.SchemesCurvesNs632MvpolyPoly654
import Proofs.MatrixLinear.MatrixLinearNs1752MvpolyPolyNe

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus Genus.PolynomialRingsNs50 PolynomialRingsNs1078 ConvexMeasureNs1032.MatrixLinearNs148

theorem coprime_eq_lem_36 : IsCoreArithmeticEqPred2748 := by
  intro hC R _ _ _ g D hg hs hD hdisc
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) (u : Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)),
      ∃ F, IsMvpolyPolySuppEqZeroPred (4 * g + 1) (4 * g) (sumDef_536 D t) (sumDef_198 D u) F := fun t u =>
    (hC.core_arithmetic_eq_lem_24118.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (polynomial_rings_prop_lem_1852 hD t)
      (polynomial_rings_prop_lem_1296 hD u)).2.2.2 g D inferInstance hD (polynomial_rings_mem_lem_130 t) (coeff_sum_eq_zero_lem_22 u)
  choose F hF using hrel
  have h_mem_hyp_2074 := MatrixLinearNs1752.submodule_eq_of_lin_indep_sum_lem hC hD hg hs hdisc F hF
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ h_mem_hyp_2074 ?_
  rintro ⟨_, ⟨l, rfl⟩⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := SchemesCurvesNs632.mvpoly_poly_prop_lem_282 hC.core_arithmetic_eq_lem_24118 (by omega) (by omega) hcop (polynomial_rings_mem_lem_130 l.1) (coeff_sum_eq_zero_lem_22 l.2)
    (polynomial_rings_prop_lem_1852 hD l.1) (polynomial_rings_prop_lem_1296 hD l.2) (hF l.1 l.2) fun x hx =>
      LinearRecurrenceNs40.deriv_mem_of_separable_lem_2 hC.core_arithmetic_eq_lem_24118 hD (by omega) (by omega) hcop (polynomial_rings_mem_lem_130 l.1) (coeff_sum_eq_zero_lem_22 l.2)
        (polynomial_rings_prop_lem_1852 hD l.1) (polynomial_rings_prop_lem_1296 hD l.2) (hF l.1 l.2) hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_560

end Arithmetic2.MilnorWood.PolynomialRingsNs482
