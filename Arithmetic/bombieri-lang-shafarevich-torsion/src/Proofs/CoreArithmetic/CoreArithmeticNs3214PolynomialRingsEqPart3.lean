import Proofs.TensorLiouville.CoreArithmeticNs3214GradingCoreArithmetic22
import Proofs.CoreArithmetic.CombinatoricsGraphNs6ConvexMeasureEq
set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem polynomial_rings_eq_lem_1846 : TensorLiouvilleStruct28 := by
  intro A _ _ n T
  obtain ⟨core_arithmetic_iff_lem_206, st, re⟩ := CombinatoricsGraphNs6.convexMeasureDef_14 n (coreArithmeticDef_22 n) fun _ => rfl
  have s : ∀ T : A, sumDef_8 n T = Polynomial.aeval T (CombinatoricsGraphNs6.coreArithmeticDef_62 n (coreArithmeticDef_22 n)) := fun T => CombinatoricsGraphNs6.matrix_linear_eq_lem_6746 T
  refine ⟨fun T' X h => ⟨fun k => CombinatoricsGraphNs6.convex_measure_eq_lem_2 h _, ?_⟩, fun R T' a b c d => ?_,
    fun g => CombinatoricsGraphNs6.witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_iff_lem_206 st g (fun k => card_abs_prod_le_lem n k T) (sumDef_8 n T) (fun _ => rfl) (s T), fun V _ _ ρ k v l h => ⟨fun j _ => ?_, ?_⟩⟩
  · rw [s, s]
    exact CombinatoricsGraphNs6.convex_measure_eq_lem_2 h _
  · rw [s, s]
    exact CombinatoricsGraphNs6.rel re R a b c d
  · refine (CombinatoricsGraphNs6.norm_le_of_matrix_abs_lem_2 ρ h _).trans ?_
    rw [CombinatoricsGraphNs6.ev core_arithmetic_iff_lem_206 j l, ite_smul, one_smul, zero_smul]
  · rw [s, CombinatoricsGraphNs6.norm_le_of_matrix_abs_lem_2 ρ h, CombinatoricsGraphNs6.deriv_sum_prod_eq_lem_4 core_arithmetic_iff_lem_206 l]

end ProjectiveVarieties.CoreArithmeticNs3214
