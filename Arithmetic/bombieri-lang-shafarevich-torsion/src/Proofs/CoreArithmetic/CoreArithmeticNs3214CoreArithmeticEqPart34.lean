import Proofs.TensorLiouville.CoreArithmeticNs3214GradingCoreArithmetic22
import Proofs.CoreArithmetic.MatrixLinearNs2338MatrixLinearMvpoly

set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_20978 : TensorLiouvilleStruct28 → IsTensorLiouvilleMemPred12 := by
  intro pl B _ _ _ A _ _ _ n O N θ θ' mv k s hs
  obtain ⟨o, -, -, -, -, -, x, y, -⟩ := (pl A n (N s)).2.2.1 (mv.matrixLinearDef_1292 s hs)
  have e : ∀ T : A, Polynomial.aeval T (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (coreArithmeticDef_22 n) j) = convexMeasureDef_370 n k T := fun T => map_sum _ _ _
  refine (MatrixLinearNs2338.witt_subspace_eq_of_mvpoly_poly_lem (N := N) ((MatrixLinearNs2338.matrix_linear_prop_of_mvpoly_poly_lem_16 (θ s) s).sub (MatrixLinearNs2338.norm_sum_le_lem (θ' s) s)) ((mv.deriv s hs).congr_left fun t => ?_)
    (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (coreArithmeticDef_22 n) j)).congr_left fun t => ?_
  · rw [MatrixLinearNs2338.wt (mv.wt s hs _).1 (mv.wt s hs _).2]
  · obtain ⟨x0, x1, -⟩ := x _ (mv.wt s hs (t - s)).1
    obtain ⟨sumDef_200, core_arithmetic_le_lem_1694, -⟩ := y _ (mv.wt s hs (t - s)).2
    rw [e, e, MatrixLinearNs2338.mvpoly_poly_exists_of_ideal_prime_lem (fun j => card_abs_prod_le_lem n j (N s)) _ _ o x0 x1 sumDef_200 core_arithmetic_le_lem_1694 k (P := convexMeasureDef_370 n k (N s)) rfl]

end ProjectiveVarieties.CoreArithmeticNs3214
