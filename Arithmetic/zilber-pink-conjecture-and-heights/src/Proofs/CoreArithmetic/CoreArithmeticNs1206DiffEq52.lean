import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.TensorLiouville.NMatrixLinearLe
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
open Matrix Complex Filter Topology PureShimura.L
variable {D D₁ : PolynomialRingsNs280} {c z : IsPolynomialRingsEqPred490 D.n ℝ} {w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ}

theorem diff_eq_lem_52 {F} (h : D.ComplexAnalyticNs154 F) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.X) (d : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0) :
    DifferentiableAt ℂ (fun t => F (w t)) 0 :=
  let ⟨_, p, q⟩ := h
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  (((p _ ⟨_, m 0 o, rfl⟩).comp 0 (d.differentiableWithinAt (s := Metric.ball 0 1)) fun t u => Set.mem_image_of_mem _ (m t u)).congr
    (fun t u => q _ (m t u))
    (q _ (m 0 o))).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
theorem diff_eq_lem_36 (a : D.ArtinGaloisNs2220 w) : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0 :=
  (differentiableOn_pi.2 a.1).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
variable (ch : N.PolynomialRingsMapsNs)
include ch
theorem polynomial_rings_prop_of_matrix_det_lem_6 (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) (a : D.ArtinGaloisNs2220 w) : DifferentiableAt ℂ (fun t => D.co (w 0) (w t)) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h := a.2.1 0 (Metric.mem_ball_self one_pos)
  have k := ((ch D).1 _ m0).2
  have u : ∀ x ∈ D.X, N.MatrixLinearNs34 D (D.e2 (D.co D.y₀ x)) := fun x b => (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ m0).2.1 _ (k x b).1)
  obtain ⟨Φ, matrix_linear_eq_lem_6810, -, ev⟩ := IsNormAbsLtPred D _ h _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := MatrixLinearNs2814.core_arithmetic_eq_lem_90 (u _ h).2 i
  generalize (D.e2 (D.co D.y₀ (w 0)))⁻¹ = B at i i'
  have d : DifferentiableAt ℂ (fun t i j => (D.e2 (D.co D.y₀ (w t)) * B) i j) 0 := differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => by
    have := differentiableAt_pi.1 (diff_eq_lem_36 a)
    simp only [PolynomialRingsNs280.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine (DifferentiableAt.comp 0 (Eq.mpr (congrArg (DifferentiableAt ℂ Φ) i) matrix_linear_eq_lem_6810.differentiableAt) d).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.tendsto.eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i) (ev _ self_mem_nhdsWithin)),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with t e b
  have g : N.MatrixLinearNs34 D (D.e2 (D.co D.y₀ (w t)) * B) := ⟨det_mul _ B ▸ (u _ (a.2.1 t b)).1.mul (isUnit_det_of_left_inverse i), MatrixLinearNs2814.mul (u _ (a.2.1 t b)).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e g
  rw [(((artinGaloisDef_260 D).2.2 _ h).2.2.2 _ y g e1).1 (w t) (((((artinGaloisDef_260 D).2.2 _ m0).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ (a.2.1 t b)).2.1))]
  exact e2
theorem core_arithmetic_eq_of_matrix_lem_374 {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} (l : Top.SchemesCurvesNs922 D₁ D α z) {x y : IsPolynomialRingsEqPred490 D₁.n ℝ} (hx : x ∈ D₁.X) (hy : y ∈ D₁.X) :
    D.co (submoduleMatrixMatrixDef_2 α *ᵥ x + z) (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = (submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ D₁.co x y := by
  have r : ∀ y, ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ y) * submoduleMatrixMatrixDef_2 α = submoduleMatrixMatrixDef_2 α * ad D₁.L ℝ y := fun y => by
    have : ∀ i, ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ Pi.single i 1) * submoduleMatrixMatrixDef_2 α = submoduleMatrixMatrixDef_2 α * ad D₁.L ℝ (Pi.single i 1) := fun i => by
      rw [show Pi.single i (1 : ℝ) = matrix_linear_prop_of_prime_lem_26 (Pi.single i 1) from funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)],
        matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, l.lie]
    rw [pi_eq_sum_univ' y]
    simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
  have a : ∀ y, D.artinGaloisDef_152 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) * (submoduleMatrixMatrixDef_2 α).map ofReal = (submoduleMatrixMatrixDef_2 α).map ofReal * D₁.artinGaloisDef_152 y := fun y => by
    rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_eq_lem_400]
    refine (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) ?_).trans (Matrix.map_mul (f := ofRealHom)))
    rw [matrix_linear_eq_lem_7480, Matrix.add_mul, r, l.cen.1, add_zero]
  have b : D.artinGaloisDef_152 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) *ᵥ mvpoly_poly_eq_lem_10 z = 0 := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_7480, add_mulVec, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910, mulVec_mulVec, l.cen.1]
    exact funext fun i => by simp [mvpoly_poly_eq_lem_10]
  have s : mvpoly_poly_eq_lem_10 (submoduleMatrixMatrixDef_2 α *ᵥ x + z) = (submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ mvpoly_poly_eq_lem_10 x + mvpoly_poly_eq_lem_10 z := matrix_linear_eq_of_matrix_lem_1158 (submoduleMatrixMatrixDef_2 α) x ▸ funext fun i => ofReal_add _ _
  have d := (((ch D).1 _ (l.mem x hx)).2 _ (l.mem y hy)).2.2.1.isUnit
  have d₁ := (((ch D₁).1 _ hx).2 _ hy).2.2.1.isUnit
  generalize (submoduleMatrixMatrixDef_2 α).map ofReal = G at a s
  have p : ∀ y, D.pm (submoduleMatrixMatrixDef_2 α *ᵥ y + z) * G = G * D₁.pm y := fun y => by
    simp only [PolynomialRingsNs280.pm, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, a]
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc]
  have q : ∀ y, (1 - D.pm (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) * G = G * (1 - D₁.pm y) := fun y => by
    rw [Matrix.mul_sub, Matrix.sub_mul, p, Matrix.mul_one, Matrix.one_mul]
  rw [PolynomialRingsNs280.co, PolynomialRingsNs280.co, s, mulVec_add, show D.pm (submoduleMatrixMatrixDef_2 α *ᵥ y + z) *ᵥ mvpoly_poly_eq_lem_10 z = 0 by simp [PolynomialRingsNs280.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, b], add_zero,
    mulVec_smul]
  simp only [mulVec_mulVec, p]
  have e : (D.pm (submoduleMatrixMatrixDef_2 α *ᵥ y + z) * D.pm (submoduleMatrixMatrixDef_2 α *ᵥ x + z) + (1 - D.pm (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) * (1 - D.pm (submoduleMatrixMatrixDef_2 α *ᵥ x + z))) * G =
      G * (D₁.pm y * D₁.pm x + (1 - D₁.pm y) * (1 - D₁.pm x)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, p, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, q, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [← nonsing_inv_mul_cancel_left _ (G * (_ * _)) d, ← Matrix.mul_assoc _ G (_ * _), e, Matrix.mul_assoc G, mul_nonsing_inv_cancel_left _ _ d₁]
variable {𝔱 U : MatrixLinearNs1520 D.n} {h_step_hyp_8978 : MatrixLinearNs1520 D₁.n} {φ : Matrix (Fin D.n) (Fin D₁.n) ℤ}
omit ch in
theorem diff_matrix_exists_lem_2 : submoduleMatrixMatrixDef_2 (φ.map Int.cast) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem diff_mem_lem (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) (l : MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z) (a : D.ArtinGaloisNs2220 w) (polynomial_rings_lt_lem_158 : w 0 = c) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.submoduleAbsDef U c) :
    ∃ w₁ : ℂ → IsPolynomialRingsEqPred490 D₁.n ℝ, w₁ 0 = D₁.y₀ ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w₁ t ∈ D₁.X ∧ φ.map Int.cast *ᵥ w₁ t + z = w t) ∧
      ∀ F, D₁.ComplexAnalyticNs154 F → DifferentiableAt ℂ (fun t => F (w₁ t)) 0 := by
  rw [l.pt.2] at m
  choose! w₁ m1 log_sum_prod_exists_lem using m
  obtain ⟨ψ, e⟩ : ∃ ψ : Matrix (Fin D₁.n) (Fin D.n) ℝ, ψ * φ.map (Int.cast : ℤ → ℝ) = 1 := by
    have : (φᵀ * φ).det ≠ 0 := fun t => by
      obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 t
      exact a (l.mvpoly_poly_le_of_submodule_lem.2.1 ((dotProduct_self_eq_zero.1 (by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, b, zero_dotProduct])).trans
        (mulVec_zero φ).symm))
    refine ⟨((φᵀ * φ).map (Int.castRingHom ℝ))⁻¹ * φᵀ.map (Int.castRingHom ℝ), ?_⟩
    rw [Matrix.mul_assoc]
    exact (congrArg _ Matrix.map_mul.symm).trans (nonsing_inv_mul _ ((Int.castRingHom ℝ).map_det (φᵀ * φ) ▸ (Int.cast_ne_zero.2 this).isUnit))
  refine ⟨w₁, ?_, fun t b => ⟨m1 t b, log_sum_prod_exists_lem t b⟩, fun F h => diff_eq_lem_52 h m1 ?_⟩
  · simpa only [mulVec_mulVec, e, one_mulVec] using congrArg (ψ *ᵥ ·) (add_right_cancel ((log_sum_prod_exists_lem 0 (Metric.mem_ball_self one_pos)).trans (polynomial_rings_lt_lem_158.trans l.pt.1)))
  refine (((ψ.map ofReal).mulVecLin.toContinuousLinearMap.differentiableAt).comp 0 (polynomial_rings_prop_of_matrix_det_lem_6 ch artinGaloisDef_260 IsNormAbsLtPred a)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t b
  show _ = ψ.map ofReal *ᵥ D.co (w 0) (w t)
  rw [polynomial_rings_lt_lem_158, l.pt.1, ← log_sum_prod_exists_lem t b, ← diff_matrix_exists_lem_2, core_arithmetic_eq_of_matrix_lem_374 ch l.mvpoly_poly_le_of_submodule_lem.1 (mem_connectedComponentIn D₁.mem) (m1 t b), mulVec_mulVec, diff_matrix_exists_lem_2]
  exact ((congrArg (· *ᵥ _) ((Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) e).trans
    (Matrix.map_one _ ofReal_zero ofReal_one)))).trans (one_mulVec _)).symm
omit ch in
theorem core_arithmetic_eq_of_val_lem_12 (l : MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z) {α : CoreArithmeticNs1920 D.n ℚ} (h : ∀ a ∈ D.cen U, α *ᵥ a = a) : submoduleMatrixMatrixDef_2 α *ᵥ z = z := by
  refine (submodule_iff_lem_198 (W := (submoduleMatrixMatrixDef_2 α).mulVecLin.eqLocus .id)).2 (fun a b => (matrix_eq_lem_1592 α a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h a b))) (matrix_linear_iff_lem_1258.2 fun ψ => matrix_linear_iff_lem_1120.2 fun x b => ?_)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose x' e using hd
  replace e : submoduleDef_248 x' = (d.1 : ℚ) • x := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  obtain ⟨x₁, rfl⟩ := (l.mvpoly_poly_le_of_submodule_lem.2.2 x').1 (e ▸ U.smul_mem _ b)
  refine (smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2) : (d.1 : ℚ) ≠ 0)).1 ?_
  rw [← smul_mulVec, ← matrix_linear_eq_zero_lem_1314, ← e, matrix_eq_lem_1910, ← submodule_mem_lem_92, show submoduleDef_248 (φ *ᵥ x₁) = φ.map Int.cast *ᵥ submoduleDef_248 x₁ from funext ((Int.castRingHom ℚ).map_mulVec φ x₁),
    ← matrix_eq_lem_1592, mulVec_mulVec, l.mvpoly_poly_le_of_submodule_lem.1.cen.1, zero_mulVec]
  exact funext fun i => by simp

end PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
