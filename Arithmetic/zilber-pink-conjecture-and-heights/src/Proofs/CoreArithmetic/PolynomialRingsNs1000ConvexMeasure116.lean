import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open PureShimura.CombinatoricsGraphNs1064.Y PureShimura.N.CoreArithmeticNs322
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
variable {D : PolynomialRingsNs280}

theorem convexMeasureDef_116 (a b c : ℂ) : HasDerivAt (fun ζ : ℂ => a + ζ * b + ζ * ζ * c) b 0 :=
  ((((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' (0 : ℂ))).mul_const c)).congr_deriv (by simp)
theorem has_deriv_eq_lem_66 (Z : IsPolynomialRingsEqPred490 D.n ℂ) : HasDerivAt (fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j) (fun i j => ad D.L ℂ Z i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have : (fun ζ : ℂ => D.e2 (ζ • Z) i j) =
        fun ζ => (1 : CoreArithmeticNs1920 D.n ℂ) i j + ζ * ad D.L ℂ Z i j + ζ * ζ * (2⁻¹ * (ad D.L ℂ Z ^ 2) i j) := funext fun ζ => by
      rw [PolynomialRingsNs280.e2, L.matrix_linear_eq_zero_lem_1314, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    show HasDerivAt (fun ζ : ℂ => D.e2 (ζ • Z) i j) (ad D.L ℂ Z i j) 0
    rw [this]
    exact convexMeasureDef_116 _ _ _
theorem derivDef_12 {C t : ℝ} (IsCoreArithmeticLtPred24 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C) {Z : IsPolynomialRingsEqPred490 D.n ℂ} (h3 : ad D.L ℂ Z ^ 3 = 0) (t0 : 0 < t)
    (h : ∀ ζ ∈ ball (0 : ℂ) t, ∃ p, IsTensorLiouvilleMemPred2 D (D.e2 (ζ • Z)) D.y₀ p) : ‖D.pm D.y₀ *ᵥ Z‖ ≤ C / t := by
  have artinGaloisDef_260 := core_arithmetic_mem_lem_478
  have ga : ∀ ζ : ℂ, MatrixLinearNs34 D (D.e2 (ζ • Z)) := fun ζ => (artinGaloisDef_260 D).1 _ (by rw [L.matrix_linear_eq_zero_lem_1314, smul_pow, h3, smul_zero])
  have matrix_linear_eq_lem_6810 : ∀ p : ℂ, PolynomialRingsRingNs (coreArithmeticDef_1116 p) fun ζ : ℂ => D.e2 (ζ • Z) := fun p => MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 (analyticAt_id.smul analyticAt_const))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → IsPolynomialRingsEqPred490 D.n ℂ, φ = fun ζ => D.co D.y₀ (IsCombinatoricsGraphExistsPred D.y₀ (D.e2 (ζ • Z))) := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ φ (ball 0 t) := fun ζ hζ => by
    rw [hφ]; exact (polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_6810 ζ) ga (combinatorics_graph_eq_lem_30 (h ζ hζ))).2.2.differentiableAt.differentiableWithinAt
  have MatrixLinearNs1222 : D.e2 ((0 : ℂ) • Z) = 1 := by rw [zero_smul, core_arithmetic_eq_lem_1408]
  have schemesCurvesDef_408 : φ 0 = 0 := by rw [congrFun hφ 0, MatrixLinearNs1222, card_exists_lem_116 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 matrix_linear_eq_zero_lem_90 (det_ne_zero_lem_2 mvpoly_poly_coeff_le_lem_62), mvpoly_poly_supp_eq_zero_lem_18]
  have b := norm_deriv_le_div_of_mapsTo_ball d (R₂ := C) (fun ζ hζ => by
    rw [schemesCurvesDef_408, mem_closedBall_zero_iff, congrFun hφ ζ]; exact IsCoreArithmeticLtPred24 _ (combinatorics_graph_eq_lem_30 (h ζ hζ)).1) t0
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, det_deriv_ne_zero_lem, k⟩ := IsNormAbsLtPred D _ mvpoly_poly_coeff_le_lem_62 _ mvpoly_poly_coeff_le_lem_62
  have CoreArithmeticNs3954 : (fun i j => D.e2 ((0 : ℂ) • Z) i j) = (1 : CoreArithmeticNs1920 D.n ℂ) := MatrixLinearNs1222
  have matrix_linear_le_lem_368 := (has_deriv_eq_lem_66 Z).continuousAt.tendsto
  rw [CoreArithmeticNs3954] at matrix_linear_le_lem_368
  have ev : φ =ᶠ[𝓝 0] Φ ∘ fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j := (matrix_linear_le_lem_368.eventually (k _ univ_mem)).mono fun ζ hζ => by
    obtain ⟨y, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hζ (ga ζ)
    rw [congrFun hφ ζ, card_exists_lem_116 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (ga ζ) polynomial_rings_eq_lem_4406]
    exact polynomial_rings_eq_lem_3516
  rw [ev.deriv_eq, (core_arithmetic_mem_of_det_lem.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (has_deriv_eq_lem_66 Z) CoreArithmeticNs3954.symm).deriv] at b
  exact (congrArg norm (det_deriv_ne_zero_lem Z rfl)).symm.trans_le b

end PureShimura.Z.PolynomialRingsNs1000
