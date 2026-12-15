import Proofs.MatrixLinear.ArtinGaloisNs1316MatrixLinearNs2886

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open PureShimura PureShimura.L Matrix Complex
variable {D : PolynomialRingsNs280} (K : MatrixLinearNs826.CoreArithmeticNs812 D) {e Ψ g g' g₂ g₂' z z' : CoreArithmeticNs1920 D.n ℂ} {J J' J₂ h_matrix_hyp_26 : CoreArithmeticNs1920 K.N ℂ} (m : CoreArithmeticNs2922 e Ψ) (p : ArtinGaloisNs1088 e g g' J J')
include m
omit K in
theorem CoreArithmeticNs2922.pp : e * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0 ∧ e * D.pm D.y₀ = 0 ∧ D.pm D.y₀ * e = 0 := by
  have a : D.artinGaloisDef_152 D.y₀ * e = 0 := (m.c _).symm.trans m.sumDef_200
  simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, sq, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, sub_mul, mul_assoc, matrix_eq_lem_1374 m.sumDef_200, m.sumDef_200, a,
    zero_mul, mul_zero, smul_zero, add_zero, sub_zero, neg_zero, and_self]
theorem CoreArithmeticNs2922.tensor_liouville_eq_lem : e * tensor_liouville_eq_lem K = 0 ∧ e * K.B = 0 ∧ K.A * e = 0 :=
  ⟨by rw [← matrix_eq_lem_1466, matrix_eq_lem_1374 m.pp.1, Matrix.zero_mul], by rw [← K.op.2.2.2.2, matrix_eq_lem_1374 m.pp.2.1, Matrix.zero_mul],
    by rw [← matrix_eq_lem_2438, Matrix.mul_assoc, m.pp.2.2, Matrix.mul_zero]⟩
omit K in
theorem CoreArithmeticNs2922.e2 {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : e *ᵥ x = 0) : e * D.e2 x = e ∧ D.e2 x * e = e := by
  have a : e * ad D.L ℂ x = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, matrix_eq_lem_1910, mulVec_neg, mulVec_mulVec, m.c, ← mulVec_mulVec, h, mulVec_zero, neg_zero, zero_mulVec]
  have b := (m.c x).symm.trans a
  simp only [PolynomialRingsNs280.e2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, matrix_eq_lem_1374 a, a, b, zero_mul, mul_zero,
    smul_zero, add_zero, and_self]
include p
theorem coreArithmeticDef_1016 : e * R (g * (tensor_liouville_eq_lem K * Jᵀ)) (g * (K.B * J')) = 0 ∧ (R' (g * (tensor_liouville_eq_lem K * Jᵀ)) (g * (K.B * J')))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * e = 0 :=
  matrix_linear_eq_zero_lem_180 m.c (by rw [matrix_eq_lem_1374 p.eg.1, matrix_eq_lem_1374 (m.tensor_liouville_eq_lem K).1, Matrix.zero_mul]) (by rw [matrix_eq_lem_1374 p.eg.1, matrix_eq_lem_1374 (m.tensor_liouville_eq_lem K).2.1, Matrix.zero_mul])
theorem sumDef_8 : let S := S' (g * (tensor_liouville_eq_lem K * Jᵀ)) (g * (K.B * J')); e * S = 0 ∧ S * e = 0 ∧ e * (g * Ψ * g') = e ∧ g * Ψ * g' * e = e ∧
    S * (g * Ψ * g') = 1 - e ∧ g * Ψ * g' * S = 1 - e := by
  intro S
  have a : e * S = 0 := (matrix_eq_lem_1374 (coreArithmeticDef_1016 K m p).1 _).trans (Matrix.zero_mul _)
  have b : S * e = 0 := (Matrix.mul_assoc _ _ _).trans (by rw [(coreArithmeticDef_1016 K m p).2, Matrix.mul_zero])
  have u := mul_eq_one_comm.1 p.gg
  have c : g * Ψ * g' * (S + e) = 1 := by
    rw [← mul_one (S + e), ← p.gg, ← mul_assoc (S + e), add_mul, matrix_linear_eq_lem_1904 p.hm p.gg, p.eg.1.trans p.eg.2.symm, ← mul_add, matrix_linear_eq_lem_11284 K p.combinatoricsGraphDef_306,
      sub_add_eq_add_sub, mul_assoc, mul_assoc, mul_assoc, matrix_eq_lem_1374 u, one_mul, matrix_eq_lem_1374 m.mvpolyPolyIdealDef_138, one_mul]
  have d := mul_eq_one_comm.1 c
  have f : e * (g * Ψ * g') = e := by
    have := congrArg (e * ·) d
    simpa only [← mul_assoc e (S + e), mul_add, a, m.complexAnalyticDef_42, zero_add, mul_one] using this
  have f' : g * Ψ * g' * e = e := by
    have := congrArg (· * e) c
    simpa only [mul_assoc _ (S + e), add_mul, b, m.complexAnalyticDef_42, zero_add, one_mul] using this
  exact ⟨a, b, f, f', by rw [← d, add_mul, f, add_sub_cancel_right], by rw [← c, mul_add, f', add_sub_cancel_right]⟩
theorem mvpoly_poly_eq_lem : SchemesCurvesNs400 K e g J J' * matrixDef_442 K e Ψ g g' J J' = 1 := by
  rw [SchemesCurvesNs400, matrixDef_442, fromCols_mul_fromRows, ← Matrix.mul_assoc, m.complexAnalyticDef_42]
  exact (congrArg (· + e) (sumDef_8 K m p).2.2.2.2.1).trans (sub_add_cancel _ _)
theorem rel (q : ArtinGaloisNs1088 e g₂ g₂' J₂ h_matrix_hyp_26) (h : MatrixLinearNs2814 D.L z) (u : z * z' = 1) (hs : g₂ * (tensor_liouville_eq_lem K * J₂ᵀ) = z * (g * (tensor_liouville_eq_lem K * Jᵀ)))
    (hy : g₂ *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = z *ᵥ g *ᵥ mvpoly_poly_eq_lem_10 D.y₀) : e * z = z * e ∧ SchemesCurvesNs400 K e g₂ J₂ h_matrix_hyp_26 = (z * (1 - e) + e) * SchemesCurvesNs400 K e g J J' ∧
      matrixDef_442 K e Ψ g₂ g₂' J₂ h_matrix_hyp_26 * (z * (1 - e) + e) = matrixDef_442 K e Ψ g g' J J' ∧
        (z * (1 - e) + e)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * (z * (1 - e) + e) = matrix_linear_mem_lem_2370 D.L ℂ := by
  have tensorLiouvilleDef_56 := mul_eq_one_comm.1 q.gg
  have ht : g₂ * (K.B * h_matrix_hyp_26) = z * (g * (K.B * J')) := by
    obtain ⟨k, hk⟩ : ∃ k, k = g₂' * (z * g) := ⟨_, rfl⟩
    have linear_recurrence_eq_lem_476 : MatrixLinearNs2814 D.L k := hk ▸ (q.hm.core_arithmetic_eq_lem_90 q.gg).mul (h.mul p.hm)
    have IsCoreArithmeticLePred110 := linear_recurrence_eq_lem_476.matrix_linear_mem_lem_2370 (g' := g' * (z' * g₂)) (by rw [hk]; simp only [mul_assoc, matrix_eq_lem_1374 p.gg, matrix_eq_lem_1374 u, one_mul, tensorLiouvilleDef_56])
    have matrixLinearDef_800 : k * D.artinGaloisDef_152 D.y₀ = D.artinGaloisDef_152 D.y₀ * k := by
      have := linear_recurrence_eq_lem_476 (mvpoly_poly_eq_lem_10 D.y₀)
      rwa [show k *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = mvpoly_poly_eq_lem_10 D.y₀ by rw [hk, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, tensorLiouvilleDef_56, one_mulVec]] at this
    have abs_ne_zero_lem_140 : k * D.pm D.y₀ = D.pm D.y₀ * k := by
      simp only [PolynomialRingsNs280.pm, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, matrix_eq_lem_1374 matrixLinearDef_800, matrixLinearDef_800]
    have sumDef_80 : tensor_liouville_eq_lem K * J₂ᵀ = k * (tensor_liouville_eq_lem K * Jᵀ) := by rw [hk, Matrix.mul_assoc, Matrix.mul_assoc, ← hs, matrix_eq_lem_1374 tensorLiouvilleDef_56, Matrix.one_mul]
    have abelian_heights_le_lem_112 : J₂ * (K.A * k) = J * K.A := by
      have := congrArg (fun M => Mᵀ * (matrix_linear_mem_lem_2370 D.L ℂ * k)) sumDef_80
      rw [mul_assoc] at IsCoreArithmeticLePred110
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, IsCoreArithmeticLePred110, matrix_eq_lem_1374 (matrix_eq_lem_2918 K), matrix_eq_lem_2918] using this
    have ak' : K.A * k = h_matrix_hyp_26 * (J * K.A) := by rw [← abelian_heights_le_lem_112, matrix_eq_lem_1374 q.combinatoricsGraphDef_306, Matrix.one_mul]
    have : k * (K.B * J') = K.B * h_matrix_hyp_26 := by
      conv_lhs => rw [← K.op.2.2.2.2, Matrix.mul_assoc, matrix_eq_lem_1374 abs_ne_zero_lem_140, ← K.matrixLinearDef_184.2]
      simp only [Matrix.mul_assoc, matrix_eq_lem_1374 ak', matrix_eq_lem_1374 K.matrixLinearDef_184.1, Matrix.one_mul, mul_eq_one_comm.1 p.combinatoricsGraphDef_306, Matrix.mul_one]
    rw [← this, hk]; simp only [Matrix.mul_assoc, matrix_eq_lem_1374 q.gg, Matrix.one_mul]
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := sumDef_8 K m p
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := sumDef_8 K m q
  obtain ⟨c1, c2⟩ := coreArithmeticDef_1016 K m p
  have matrix_linear_eq_lem_12938 := (coreArithmeticDef_1016 K m q).2
  rw [SchemesCurvesNs400, matrixDef_442, SchemesCurvesNs400, matrixDef_442]
  rw [hs, ht] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 core_arithmetic_le_lem_4402 val_fld_2500 matrix_linear_eq_lem_12938 ⊢
  have s := matrix_linear_eq_lem_1904 (s := g * (tensor_liouville_eq_lem K * Jᵀ)) (τ := g * (K.B * J')) h u
  generalize g * Ψ * g' = σ, g₂ * Ψ * g₂' = σ₂, S' (g * (tensor_liouville_eq_lem K * Jᵀ)) (g * (K.B * J')) = S,
    S' (z * (g * (tensor_liouville_eq_lem K * Jᵀ))) (z * (g * (K.B * J'))) = S₂ at *
  have d1 : e * (z * (1 - e)) = 0 := by rw [← polynomial_rings_le_lem_1056, matrix_eq_lem_1374 s.symm, mul_assoc, matrix_eq_lem_1374 mvpoly_poly_eq_lem_1986, zero_mul]
  have d2 : (1 - e) * (z * e) = 0 := by rw [← val_fld_2500, mul_assoc, matrix_eq_lem_1374 s, mul_assoc, a2, mul_zero, mul_zero]
  have complexAnalyticDef_58 : e * z = z * e := by
    rw [mul_sub, mul_sub, mul_one, sub_eq_zero] at d1
    rw [sub_mul, one_mul, sub_eq_zero] at d2
    exact d1.trans d2.symm
  have matrix_det_deriv_eq_lem_18 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, m.complexAnalyticDef_42, sub_self]
  have schemesCurvesDef_654 : z * (1 - e) = (1 - e) * z := by rw [mul_sub, sub_mul, complexAnalyticDef_58, mul_one, one_mul]
  have matrix_le_lem_204 := h.matrix_linear_mem_lem_2370 u
  have scheme_eq_lem_284 : (1 - e)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * (1 - e) := by rw [transpose_sub, transpose_one, sub_mul, matrix_linear_eq_lem_4256 m.c, mul_sub, one_mul, mul_one]
  refine ⟨complexAnalyticDef_58, ?_, ?_, ?_⟩
  · rw [mul_fromCols, (matrix_eq_lem_1982 h).1, Matrix.add_mul, Matrix.mul_assoc z, Matrix.sub_mul, c1, Matrix.one_mul, sub_zero, add_zero, add_mul,
      mul_assoc, matrix_det_deriv_eq_lem_18, mul_zero, zero_add, m.complexAnalyticDef_42]
  · have t : σ₂ * (z * (1 - e)) = z * ((1 - e) * σ) := by
      conv_lhs => rw [← polynomial_rings_le_lem_1056, matrix_eq_lem_1374 s.symm, mul_assoc, matrix_eq_lem_1374 val_fld_2500, ← mul_assoc, ← schemesCurvesDef_654, mul_assoc]
    rw [fromRows_mul, mul_add e, d1, zero_add, m.complexAnalyticDef_42, Matrix.mul_assoc _ σ₂, mul_add, t, polynomial_rings_exists_lem_690, Matrix.mul_add, matrix_linear_eq_lem_12938, add_zero, (matrix_eq_lem_1982 h).2,
      transpose_mul, Matrix.mul_assoc _ zᵀ, Matrix.mul_assoc _ (zᵀ * _), matrix_eq_lem_1374 matrix_le_lem_204, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_sub, c2, Matrix.mul_one, sub_zero]
  · have t : (z * (1 - e))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * e = 0 := by rw [schemesCurvesDef_654, transpose_mul, mul_assoc, mul_assoc, matrix_eq_lem_1374 scheme_eq_lem_284, mul_assoc, matrix_det_deriv_eq_lem_18, mul_zero, mul_zero]
    rw [transpose_add, add_mul, add_mul, mul_add, t, matrix_linear_eq_lem_4256 m.c, mul_assoc _ e, mul_add e, d1, zero_add, m.complexAnalyticDef_42, transpose_mul,
      mul_assoc _ zᵀ, mul_assoc _ (zᵀ * _), matrix_eq_lem_1374 matrix_le_lem_204, matrix_eq_lem_1374 scheme_eq_lem_284, mul_assoc, mul_sub (1 - e), matrix_det_deriv_eq_lem_18, add_zero, ← mul_add]
    simp
theorem IsMatrixLinearLePred (v : IsPolynomialRingsEqPred490 D.n ℂ) : ((∃ u, g *ᵥ tensor_liouville_eq_lem K *ᵥ u = v) ↔ ∃ u, (SchemesCurvesNs400 K e g J J' * ArtinGaloisNs46 K) *ᵥ u = v) ∧
    (K.A *ᵥ g' *ᵥ v = 0 ↔ ∃ u, (SchemesCurvesNs400 K e g J J' * CoreArithmeticNs38 K) *ᵥ u = v) := by
  have u := mul_eq_one_comm.1 p.gg
  have a : SchemesCurvesNs400 K e g J J' * ArtinGaloisNs46 K = g * (tensor_liouville_eq_lem K * (Jᵀ * (K.Bᵀ * matrix_linear_mem_lem_2370 D.L ℂ))) := by
    simp only [SchemesCurvesNs400, R, ArtinGaloisNs46, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have t : K.A * (g' * SchemesCurvesNs400 K e g J J') = fromCols (fromCols (fromCols 0 J') 0) 0 := by
    rw [SchemesCurvesNs400, (matrix_eq_lem_1982 p.hm).1, mul_fromCols, matrix_eq_lem_1374 u, Matrix.one_mul, mul_fromCols, matrix_linear_eq_zero_lem_1452, ← p.eg.2, matrix_eq_lem_1374 u, one_mul, (m.tensor_liouville_eq_lem K).2.2]
  refine ⟨⟨fun ⟨w, h⟩ => ⟨tensor_liouville_eq_lem K *ᵥ J'ᵀ *ᵥ w, ?_⟩, fun ⟨w, h⟩ => ⟨_, by rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec]⟩⟩,
    fun h => ⟨matrixDef_442 K e Ψ g g' J J' *ᵥ v, ?_⟩, fun ⟨w, h⟩ => ?_⟩
  · rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (K.Bᵀ * _) (tensor_liouville_eq_lem K), matrix_eq_lem_2672, one_mulVec, mulVec_mulVec w Jᵀ,
      ← transpose_mul, p.combinatoricsGraphDef_306, transpose_one, one_mulVec]
  · have o : SchemesCurvesNs400 K e g J J' *ᵥ matrixDef_442 K e Ψ g g' J J' *ᵥ v = v := by rw [mulVec_mulVec, mvpoly_poly_eq_lem K m p, one_mulVec]
    generalize matrixDef_442 K e Ψ g g' J J' *ᵥ v = w at o
    rw [← o, mulVec_mulVec w, mulVec_mulVec w, t, fromCols_mulVec,         fromCols_mulVec, fromCols_mulVec] at h
    simp only [zero_mulVec, add_zero, zero_add] at h
    have := congrArg (J *ᵥ ·) h
    simp only [mulVec_mulVec, mul_eq_one_comm.1 p.combinatoricsGraphDef_306, one_mulVec,     mulVec_zero] at this
    rw [← mulVec_mulVec, ← o]
    refine congrArg _ (funext fun c => ?_)
    rw [CoreArithmeticNs38, mulVec_diagonal]
    rcases c with ((c | c) | c) | c
    exacts [one_mul _, (zero_mul _).trans (congrFun this c).symm,          one_mul _, one_mul _]
  · rw [← h, mulVec_mulVec w, mulVec_mulVec w, ← Matrix.mul_assoc g', ← Matrix.mul_assoc, t]
    refine (congrArg (· *ᵥ w) (Matrix.ext fun i c => ?_)).trans (zero_mulVec w)
    rw [CoreArithmeticNs38, mul_diagonal]
    rcases c with ((c | c) | c) | c <;> simp

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
