import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix Complex Filter Topology MatrixLinearNs642.B PureShimura.ComplexAnalyticNs6 PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144 PureShimura.ComplexAnalyticNs6.MatrixLinearNs984 PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476)
variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) {t : CoreArithmeticNs1920 D.n ℝ} (g : CoreArithmeticNs1730 D t) {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include g h

theorem matrix_linear_eq_lem_1184 : AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v := by
  have artinGaloisDef_260 := L.core_arithmetic_mem_lem_478
  obtain ⟨F, -, hF⟩ := left c
  have core_arithmetic_eq_lem_4396 : ∀ u, MatrixLinearNs34 D (D.e2 (c.B *ᵥ u)) := fun u => (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ matrix_linear_mem_lem_1022).2.1 _ (core_arithmetic_eq_lem_17600 (matrix_linear_eq_zero_lem_130 c u)))
  have ga : ∀ u, MatrixLinearNs34 D (t.map ofReal * D.e2 (c.B *ᵥ u)) := fun u => N.CoreArithmeticNs322.matrix_linear_eq_lem_2506 (det_eq_lem_268 g.1) (core_arithmetic_eq_lem_4396 u)
  have tg : ∀ u ∈ c.Ω, IsTensorLiouvilleMemPred2 D (t.map ofReal * D.e2 (c.B *ᵥ u)) D.y₀ (t *ᵥ c.pt u) := fun u hu => by
    have tr := (((L.core_arithmetic_eq_lem_4782 D).1 _ matrix_linear_mem_lem_1022).2 _ (c.bij.1 u hu).1).2.1
    rw [matrix_linear_eq_lem_13114 c hu] at tr
    exact (CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_9512 artinGaloisDef_260 matrix_linear_mem_lem_1022 (core_arithmetic_eq_lem_4396 u) tr (det_eq_lem_268 g.1)).1 (combinatorics_graph_eq_lem_684 g (c.bij.1 u hu).1)
  have matrix_linear_eq_lem_6810 : PolynomialRingsRingNs (coreArithmeticDef_1116 v) fun u => t.map ofReal * D.e2 (c.B *ᵥ u) := (PolynomialRingsRingNs.const _).mul (MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 (matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin v)))
  refine ((matrix_linear_prop_of_mvpoly_poly_lem_16 F _).comp (CombinatoricsGraphNs1064.Y.polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred matrix_linear_mem_lem_1022 matrix_linear_eq_lem_6810 ga (tg v h)).2.2).congr ((c.op.1.eventually_mem h).mono fun u hu => ?_)
  show F (D.co D.y₀ (CombinatoricsGraphNs1064.Y.IsCombinatoricsGraphExistsPred D.y₀ (t.map ofReal * D.e2 (c.B *ᵥ u)))) = c.cd (t *ᵥ c.pt u)
  rw [CombinatoricsGraphNs1064.Y.card_exists_lem_116 artinGaloisDef_260 matrix_linear_mem_lem_1022 (ga u) (tg u hu)]
  exact hF _ (g.2 _ (c.bij.1 u hu).1)

theorem matrix_det_deriv_eq_lem_2 : D.detDef_26 (t.map ofReal) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap).det = 1 := by
  have hc := L.matrix_linear_eq_lem_10916
  have ce := L.submodule_eq_lem_448
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 _ (g.2 _ (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (t *ᵥ c.pt v)) v
    (c.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt
    ((matrix_linear_eq_lem_1184 c g h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap t.mulVecLin).hasFDerivAt.comp v
        (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (g.2 _ (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (t *ᵥ c.pt v)) (A *ᵥ w) = t *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have matrix_linear_eq_lem_9940 : ∀ η w, D.artinGaloisDef_152 D.y₀ *ᵥ η = I • η →
      matrixLinearDef_2 D (t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = matrixLinearDef_2 D η (c.B *ᵥ w) := fun η w e => by
    have f := matrixDef_10 c hc ce h e
    have p := mvpoly_poly_eq_lem_28 c hc ce m1 (u := t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [log_sum_prod_exists_lem, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_linear_eq_of_matrix_lem_1158, mulVec_mulVec, ← (det_eq_lem_268 g.1).2, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) artinGaloisDef_232
      (convexMeasureDef_696 D.mem) (shift (matrix_linear_eq_zero_lem_130 c v)) (matrix_linear_eq_zero_lem_130 c w)
    have z' : ∀ x, matrixLinearDef_2 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_analytic_eq_lem_522, z, map_zero]
    rw [e2, L.matrix_linear_eq_of_matrix_lem_1158, complex_analytic_eq_lem_162, N.CoreArithmeticNs322.core_arithmetic_mem_lem_822 (det_eq_lem_268 g.1), ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((mvpoly_poly_eq_lem_28 c hc ce h f w).symm.trans p)]
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := submodule_abs_le_of_matrix_lem c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * t.map ofReal * D.e2 (c.B *ᵥ v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = matrix_linear_mem_lem_2370 D.L ℂ := mvpoly_poly_coeff_eq_lem_76 fun u x => by
    have b : ∀ s w, matrixLinearDef_2 D (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ s) (c.B *ᵥ w) = matrixLinearDef_2 D s (c.B *ᵥ w) := fun s w => by
      rw [← complex_analytic_eq_lem_216, core_arithmetic_eq_lem_17600 (matrix_linear_eq_zero_lem_130 c w)]
    have a := matrix_linear_eq_lem_9940 _ (G *ᵥ x) (core_arithmetic_eq_lem_9828 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← complex_analytic_eq_lem_162, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = matrixLinearDef_2 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, complex_analytic_eq_lem_216, matrix_linear_mem_lem_1780 (core_arithmetic_eq_lem_9828 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [PolynomialRingsNs280.detDef_26, matrix_linear_eq_lem_13114 c h]
  exact mul_right_cancel₀ (det_ne_zero_lem_14 D.mem) (this.trans (one_mul _).symm)

omit g h in
theorem matrix_det_eq_lem_218 : IsMvpolyPolyDetMemPred := fun _ c _ g _ h => ⟨matrix_linear_eq_lem_1184 c g h, by
  rw [mul_comm, ← matrix_det_deriv_eq_lem_2 c g h, LinearMap.det_toMatrix']⟩

end PureShimura.Z.PolynomialRingsNs1000
