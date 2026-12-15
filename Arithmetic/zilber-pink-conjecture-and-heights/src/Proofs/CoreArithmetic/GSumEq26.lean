import Proofs.MatrixLinear.GSubmodule176
import Proofs.MatrixLinear.GMatrixLinearMemPart3
import Proofs.MatrixLinear.PolynomialRingsNs1260MatrixLinearExists
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs296DetEq294
import Proofs.MatrixLinear.AbMatrixLinearLe
import Proofs.MatrixLinear.AbMatrixLinearEq
import Proofs.PolynomialRings.AbPolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H.G
open PureShimura PureShimura.H PureShimura.MatrixLinearNs1216 PureShimuraBounds.K PolynomialRingsNs1260 Ab
theorem sum_eq_lem_26 : IsCoreArithmeticEqPred1016 := fun ch artinGaloisDef_260 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 prod_eq_of_matrix_sum_lem matrixLinearDef_1292 D R c₀ h l => by
  have z := submoduleDef_176 h
  have b := ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 h.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 6)
  have le : ∀ {P : ℕ → Prop} {c}, P c → c ≤ (coreArithmeticDef_2880 b).convex_measure_le_lem_54 99 → Le R 120 P := fun p q => ⟨_, q.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))), p⟩
  have := z.polynomial_rings_eq_lem_2
  have := z.dt
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) c₀ 0 := ⟨ArtinGaloisNs2270.IsIdealAbsExistsPred (j := 6) l⟩
  obtain ⟨g, g1, g2⟩ := abelianHeightsDef_230 (matrixLinearDef_1292 (Fin D.n × Fin D.n) _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b (j := 1)) (absDef (coreArithmeticDef_2880 b) _ 1))
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) g 9 := ⟨g1.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Module.finrank ℝ (CoreArithmeticNs1920 D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) 9 := ⟨by
    rw [Module.finrank_matrix, Module.finrank_self]; exact absDef _ _ _⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := z.us
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) u 0 := ⟨u1⟩
  obtain ⟨e, _, e2⟩ := complex_analytic_le_lem_50 z
  obtain ⟨p, _, p2⟩ := matrix_linear_exists_lem_1108 lv z
  obtain ⟨t, _, t2⟩ := matrix_linear_eq_lem_7422 z
  obtain ⟨n, _, polynomial_rings_not_lem_24⟩ := matrix_linear_eq_lem_5166 (s := coreArithmeticDef_2880 b) lv (matrix_linear_eq_lem_3784 D) g2
  obtain ⟨k, _, linear_recurrence_eq_lem_500⟩ := matrix_linear_eq_lem_7316 (s := coreArithmeticDef_2880 b) (c₀ := c₀) core_arithmetic_le_lem_6338 prod_eq_of_matrix_sum_lem e2 (matrix_linear_eq_lem_7330 core_arithmetic_eq_lem_20322) p2 (matrix_linear_eq_lem_4142 ch artinGaloisDef_260 z) polynomial_rings_not_lem_24
  exact ⟨le e2 (absDef _ _ _), le (matrix_linear_eq_lem_3784 D) (absDef _ _ _), le (matrix_linear_eq_lem_12738 g2) (absDef _ _ _), le (matrix_linear_eq_lem_10086 lv matrix_linear_le_lem_506 core_arithmetic_eq_lem_12564 (matrix_linear_eq_lem_3784 D) t2) (absDef _ _ _),
    le (matrix_linear_prop_lem_256 lv val_fld_3436 val_fld_3346 (CombinatoricsGraphNs296.det_eq_lem_294 D)) (absDef _ _ _), le (matrix_linear_eq_lem_7330 core_arithmetic_eq_lem_20322) (absDef _ _ _), le linear_recurrence_eq_lem_500 (absDef _ _ _)⟩
end PureShimuraBounds.H.G
