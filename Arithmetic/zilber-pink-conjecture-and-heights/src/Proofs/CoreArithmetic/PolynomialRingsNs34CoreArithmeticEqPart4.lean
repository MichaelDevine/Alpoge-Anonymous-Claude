import Proofs.CoreArithmetic.PolynomialRingsNs34DiffDerivEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_13648 {T : Closed2} {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.coreArithmeticDef_804 φ (a.app g S) = a.app g (T.coreArithmeticDef_804 φ S) := by
  unfold Closed2.coreArithmeticDef_804
  rw [a.sup g _ hS _ (T.submodule_lt_lem_10 _ _ Closed2.convex_measure_le_lem_3976), a.convex_measure_mem_lem_80]

theorem core_arithmetic_eq_of_prime_lem_120 (A : MatrixLinearNs110) (ℓ : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (φ : ℝ) (U U' : A.M.Sub Unit) :
    CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ φ (convexMeasureDef_344 A g U) (convexMeasureDef_344 A g U') = CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ φ U U' := by
  have hU : A.IsPolynomialRingsExistsPred102 ℓ U ∈ (A.pl ℓ).T.C Unit := (A.prop_fld_224 ℓ U).1.1
  have hU' : A.IsPolynomialRingsExistsPred102 ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.prop_fld_224 ℓ U').1.1
  have hW : (A.pl ℓ).T.coreArithmeticDef_804 φ (A.IsPolynomialRingsExistsPred102 ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold Closed2.coreArithmeticDef_804
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.submodule_lt_lem_10 _ _ Closed2.convex_measure_le_lem_3976)
  unfold CoreArithmeticNs3746.coreArithmeticDef_2672 convexMeasureDef_344
  rw [← A.prop_fld_916 ℓ g Unit U, ← A.prop_fld_916 ℓ g Unit U', core_arithmetic_eq_lem_13648 (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ) g φ hU',
    (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).rel g _ hU _ hW]

theorem core_arithmetic_eq_lem_5722 : CoreArithmeticNs2858 := by
  intro A g m φ U U'
  unfold CoreArithmeticNs908.logSumDef_22
  exact Finset.sum_congr rfl fun ℓ _ => by rw [core_arithmetic_eq_of_prime_lem_120]

end Arithmetic2.E.PolynomialRingsNs34
