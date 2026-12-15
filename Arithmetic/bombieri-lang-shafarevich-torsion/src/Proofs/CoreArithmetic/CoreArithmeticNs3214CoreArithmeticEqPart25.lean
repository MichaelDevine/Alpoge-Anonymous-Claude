import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
import Proofs.ConvexMeasure.ConvexMeasureNs152MvpolyPolyEq
set_option autoImplicit false

namespace SmoothHypersurfaces.CoreArithmeticNs3214
open Filter
theorem core_arithmetic_eq_lem_9136 : CoreArithmeticNs134 → PolynomialRingsNs106 → IsProdEqZeroPred2 → AbelianHeightsNs18 → IsNormSumLePred10 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_mem_lem_1406 deg_prod_eq_lem cyc n S _ _ M g h a b le u
  obtain ⟨μ, hμ⟩ := matrix_linear_mem_lem_1406 n
  obtain ⟨fin, lim⟩ := cyc n S M
  have t := fun P => (lim P u).norm.pow 2
  have := le_of_tendsto_of_tendsto' (t g) (((tendsto_finsetSum Finset.univ fun i _ => t (h i)).const_mul a).add ((t 1).const_mul b)) fun k => by
    obtain ⟨s, p, q, v, core_arithmetic_eq_lem_15176, e⟩ := fin k u
    obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := ConvexMeasureNs152.norm_integral_eq_of_measurable_lem (μ := μ) (m := M.m) (m' := M.m') M.artin_galois_exists_lem_864 (fun g h => ((witt_subspace_eq_of_mvpoly_poly_lem_350 n S M).mm g h).2.1) p q v fun i j => ConvexMeasureNs152.mvpoly_poly_eq_lem_28 fun α β =>
      ⟨(hμ α β).1, by rw [deg_prod_eq_lem n S M α β _ _ (core_arithmetic_eq_lem_15176 j) (core_arithmetic_eq_lem_15176 i), (hμ α β).2]; simp only [DFunLike.coe_fn_eq]⟩
    rw [← e] at hf
    exact ConvexMeasureNs152.matrix_linear_prop_of_mvpoly_poly_lem_2 linear_recurrence_eq_lem_96 hf le
  simpa using this
end SmoothHypersurfaces.CoreArithmeticNs3214
