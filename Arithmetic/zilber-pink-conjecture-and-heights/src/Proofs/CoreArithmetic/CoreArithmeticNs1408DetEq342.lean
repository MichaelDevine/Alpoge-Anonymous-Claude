import Proofs.CoreArithmetic.CoreArithmeticNs1408Prime224
import Proofs.ComplexAnalytic.ComplexAnalyticNs114ComplexAnalyticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
open Matrix Complex Filter Topology
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110 matrixLinearDef_806)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 artin_galois_eq_lem_7100 E core_arithmetic_eq_lem_25450 CombinatoricsGraphNs820)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144 (matrix_linear_prop_of_mvpoly_poly_lem_16)
variable {D : PolynomialRingsNs280} {x y y' : IsPolynomialRingsEqPred490 D.n ℝ} {ξ η Z : IsPolynomialRingsEqPred490 D.n ℂ} {G : CoreArithmeticNs1920 D.n ℂ} {f : IsMatrixDetPrimeExistsPred2 D} {k : ℕ} {φ : IsPolynomialRingsEqPred490 D.n ℂ → ℂ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a b K P P' Q Q' g g' M : Matrix κ κ ℂ}
theorem det_eq_lem_342 (c : b * a = a * b) (h0 : b ^ 3 = 0) (h1 : (a + b) ^ 3 = 0) (h2 : (a - b) ^ 3 = 0) : a * (a * b) = 0 := by
  have c' : ∀ X, b * (a * X) = a * (b * X) := fun X => by rw [← mul_assoc, c, mul_assoc]
  simp only [pow_three, mul_add, add_mul, mul_sub, sub_mul, c, c'] at h0 h1 h2
  linear_combination (norm := module) (6 : ℂ)⁻¹ • h1 - (6 : ℂ)⁻¹ • h2 - (3 : ℂ)⁻¹ • h0
theorem det_sum_exists_lem (u : K.det ≠ 0) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  exact ⟨fun h => N.CoreArithmeticNs322.det_ne_zero_lem_136 u (by rw [← e2, ← e1, h]), fun h => transpose_injective (N.CoreArithmeticNs322.det_eq_lem_66 u (by rw [e2, e1, h]))⟩
theorem core_arithmetic_exists_of_matrix_lem_16 (h : CombinatoricsGraphNs820 P Q g) (k : P * (M * P) = M * P) : (Q * (g * M * g⁻¹)).trace = (P * M).trace := by
  have e : g * M * g⁻¹ * Q = g * P * (M * P) * g⁻¹ * Q := by
    rw [mul_assoc g P, k, mul_assoc _ g⁻¹, mul_assoc _ g⁻¹, ← mul_assoc g, mul_assoc _ P, h.b]
  rw [trace_mul_comm, e, trace_mul_comm, ← mul_assoc, ← mul_assoc Q, h.a, trace_mul_comm, mul_assoc g,
    nonsing_inv_mul_cancel_left _ _ h.u, k, trace_mul_comm]
end
theorem core_arithmetic_eq_lem_15802 (y : IsPolynomialRingsEqPred490 D.n ℝ) : (D.mvpoly_poly_coeff_ne_zero_lem y)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * D.pm y := by
  have := congrArg transpose (N.CoreArithmeticNs322.core_arithmetic_eq_lem_13730 (mvpoly_poly_eq_lem_10 y))
  rw [transpose_mul, transpose_mul, transpose_transpose, L.matrix_eq_zero_lem_248] at this
  exact this.symm
theorem IsCoreArithmeticLePred342 (hy : y ∈ D.X) (h : D.pm y *ᵥ Z = 0) : D.mvpoly_poly_coeff_ne_zero_lem y * (ad D.L ℂ Z * D.mvpoly_poly_coeff_ne_zero_lem y) = ad D.L ℂ Z * D.mvpoly_poly_coeff_ne_zero_lem y :=
  (det_sum_exists_lem (L.det_ne_zero_lem_14 D.mem) (core_arithmetic_eq_lem_15802 y) (core_arithmetic_eq_lem_15802 y) ((L.matrix_linear_eq_lem_290 Z).trans (mul_neg _ _).symm)).2 (by
    rw [mul_neg, neg_mul]
    exact congrArg _ (N.CoreArithmeticNs322.core_arithmetic_eq_lem_21722 (N.CoreArithmeticNs322.convexMeasureDef_696 hy) h))
theorem core_arithmetic_eq_lem_14346 (σ : ℂ →+* ℂ) (a : MatrixLinearNs34 D G) (m : CombinatoricsGraphNs820 ((D.mvpoly_poly_coeff_ne_zero_lem y).map σ) (D.mvpoly_poly_coeff_ne_zero_lem y') G) :
    (D.pm y).map σ * G⁻¹ * D.pm y' = (D.pm y).map σ * G⁻¹ ∧ D.pm y' * G * (D.pm y).map σ = D.pm y' * G := by
  have s : (matrix_linear_mem_lem_2370 D.L ℂ).map σ = matrix_linear_mem_lem_2370 D.L ℂ := Matrix.ext fun _ _ => map_intCast σ _
  have p : ((D.mvpoly_poly_coeff_ne_zero_lem y).map σ)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * (D.pm y).map σ := by
    rw [← s, ← Matrix.map_mul, ← core_arithmetic_eq_lem_15802, Matrix.map_mul]; rfl
  have u := mul_nonsing_inv _ a.1
  have k : ∀ g g' : CoreArithmeticNs1920 D.n ℂ, MatrixLinearNs34 D g → g * g' = 1 → gᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * g' := fun g g' a e =>
    ((congrArg (· * g') (N.CoreArithmeticNs322.core_arithmetic_mem_lem_822 a)).symm.trans (by rw [mul_assoc, e, mul_one])).symm
  exact ⟨(det_sum_exists_lem (L.det_ne_zero_lem_14 D.mem) p (core_arithmetic_eq_lem_15802 y') (k _ _ a u)).1 m.a,
    (det_sum_exists_lem (L.det_ne_zero_lem_14 D.mem) (core_arithmetic_eq_lem_15802 y') p (k _ _ (matrix_linear_eq_lem_110 a u) (nonsing_inv_mul _ a.1))).1 m.b⟩
theorem matrix_linear_prop_of_matrix_lem (σ : ℂ →+* ℂ) (hy : y ∈ D.X) (a : MatrixLinearNs34 D G) (m : CombinatoricsGraphNs820 ((D.mvpoly_poly_coeff_ne_zero_lem y).map σ) (D.mvpoly_poly_coeff_ne_zero_lem y') G) (Z : IsPolynomialRingsEqPred490 D.n ℂ) :
    (D.pm y *ᵥ Z = 0 ↔ D.pm y' *ᵥ G *ᵥ (σ ∘ Z) = 0) ∧
      (D.pm y *ᵥ Z = 0 → σ (D.mvpoly_poly_coeff_ne_zero_lem y * ad D.L ℂ Z).trace = (D.mvpoly_poly_coeff_ne_zero_lem y' * ad D.L ℂ (G *ᵥ (σ ∘ Z))).trace) := by
  obtain ⟨d1, d2⟩ := core_arithmetic_eq_lem_14346 σ a m
  refine ⟨⟨fun h => ?_, fun h => funext fun i => σ.injective ?_⟩, fun h => ?_⟩
  · rw [mulVec_mulVec, ← d2, ← mulVec_mulVec, linear_recurrence_eq_lem_50, h]
    exact (congrArg _ (funext fun _ => map_zero σ)).trans (mulVec_zero _)
  · have := congrArg (· *ᵥ G *ᵥ (σ ∘ Z)) d1
    simp only [← mulVec_mulVec, h, mulVec_zero] at this
    rw [mulVec_mulVec _ G⁻¹, nonsing_inv_mul _ a.1, one_mulVec, linear_recurrence_eq_lem_50] at this
    exact (congrFun this i).symm.trans (map_zero σ).symm
  · rw [← mul_nonsing_inv_cancel_right G (ad D.L ℂ (G *ᵥ _)) a.1, ← a.2, matrix_sum_eq_lem_132,
      core_arithmetic_exists_of_matrix_lem_16 m (by rw [← Matrix.map_mul, ← Matrix.map_mul, IsCoreArithmeticLePred342 hy h]), ← Matrix.map_mul]
    exact map_sum σ _ _
theorem mvpoly_poly_ne_zero_lem_320 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u j : F → ℂ} {p : F} (hu : DifferentiableAt ℂ u p)
    (hj : DifferentiableAt ℂ j p) (n : j p ≠ 0) (W : F) :
    fderiv ℂ (fun q => u q / j q ^ k) p W = (fderiv ℂ u p W - k * (fderiv ℂ j p W / j p) * u p) / j p ^ k := by
  have := (hu.hasFDerivAt.mul (((hasDerivAt_pow k (j p)).inv (pow_ne_zero k n)).comp_hasFDerivAt p hj.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun this W).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, Pi.inv_apply]
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

variable (D) in
def tau_2 : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) ∘ₗ L.matrixDef_478 D.L ℂ)
variable (K : CoreArithmeticNs812 D)
def polynomial_rings_exists_lem_10 : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] Fin K.N → ℂ := LinearMap.toContinuousLinearMap K.A.mulVecLin
theorem matrix_linear_eq_of_zmod_lem_94 (z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    K.V z p = (p.1 * (z.1 - tau_2 D (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)), polynomial_rings_exists_lem_10 K (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)) := rfl
theorem core_arithmetic_eq_lem_176 (v : Fin K.N → ℂ) : D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := by rw [mulVec_mulVec, K.op.2.2.2.2]
theorem core_arithmetic_eq_lem_22218 (Z : IsPolynomialRingsEqPred490 D.n ℂ) : K.B *ᵥ polynomial_rings_exists_lem_10 K Z = D.pm D.y₀ *ᵥ Z := (mulVec_mulVec _ _ _).trans (by rw [K.matrixLinearDef_184.2])
theorem core_arithmetic_eq_zero_lem_638 (v : Fin K.N → ℂ) : polynomial_rings_exists_lem_10 K (K.B *ᵥ v) = v := (mulVec_mulVec v K.A K.B).trans (by rw [K.matrixLinearDef_184.1, one_mulVec])
theorem abelianHeightsDef_700 (h : D.pm D.y₀ *ᵥ Z = 0) : polynomial_rings_exists_lem_10 K Z = 0 := by rw [← core_arithmetic_eq_zero_lem_638 K (polynomial_rings_exists_lem_10 K Z), core_arithmetic_eq_lem_22218, h, map_zero]
theorem matrix_linear_eq_lem_8260 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.pm D.y₀ *ᵥ (-ξ) = -ξ := by rw [mulVec_neg, h]
omit K in
theorem abelian_heights_eq_of_ideal_prime_lem (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : ad D.L ℂ ξ *ᵥ η = 0 := by
  rw [← k, mulVec_mulVec]
  exact (congrArg (· *ᵥ η) (N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_684 (N.CoreArithmeticNs322.convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62) h)).trans (zero_mulVec _)
theorem core_arithmetic_eq_lem_13344 (z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (K.V z) p :=
  have b : AnalyticAt ℂ (fun q : ℂ × (Fin K.N → ℂ) => D.e2 (-(K.B *ᵥ q.2)) *ᵥ z.2) p :=
    core_arithmetic_iff_lem_476.1 ((MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 ((matrix_linear_prop_of_mvpoly_poly_lem_16 K.B.mulVecLin _).comp analyticAt_snd)).mvpoly_poly_eq_lem_14).matrix_linear_eq_lem_120 (MatrixLinearNs2564.const _))
  (analyticAt_fst.mul (analyticAt_const.sub (((tau_2 D).analyticAt _).comp b))).prod (((polynomial_rings_exists_lem_10 K).analyticAt _).comp b)
theorem diff_deriv_eq_zero_lem_2 (a : ℂ) (v : Fin K.N → ℂ) (p : ℂ × (Fin K.N → ℂ)) : K.V (a, K.B *ᵥ v) p = (p.1 * a, v) := by
  rw [matrix_linear_eq_of_zmod_lem_94, core_arithmetic_eq_zero_lem_14 (matrix_linear_eq_lem_8260 (core_arithmetic_eq_lem_176 K _)) (core_arithmetic_eq_lem_176 K _), core_arithmetic_eq_zero_lem_638, show tau_2 D (K.B *ᵥ v) = 0 from
    (congrArg trace (core_arithmetic_eq_zero_lem_122 (core_arithmetic_eq_lem_176 K v))).trans (trace_zero _ _), sub_zero]
theorem deriv_eq_of_diff_lem_4 (z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) (s : ℂ) {v : Fin K.N → ℂ} (h : DifferentiableAt ℂ (fun v => f (K.pt v)) v) :
    val_iff_lem_160 K.V z (K.hat k f) (s, v) = s ^ k * (k * z.1 * f (K.pt v) + (fderiv ℂ (fun v => f (K.pt v)) v
      (polynomial_rings_exists_lem_10 K (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2)) - k * tau_2 D (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2) * f (K.pt v))) := by
  have := (((hasDerivAt_pow k s).comp_hasFDerivAt (s, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (s, v)))).mul
    (h.hasFDerivAt.comp (s, v) (hasFDerivAt_snd (𝕜 := ℂ) (p := (s, v))))).fderiv
  refine (DFunLike.congr_fun this _).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, matrix_linear_eq_of_zmod_lem_94,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    ring
theorem deriv_eq_of_diff_lem_42 (hy : y ∈ D.X) (h : DifferentiableAt ℂ (fun v => f (K.pt v)) (K.cd y)) : K.IsHasSumEqPred k Z f y =
    fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (polynomial_rings_exists_lem_10 K (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z)) -
      k * tau_2 D (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z) * f y := by
  rw [CoreArithmeticNs812.IsHasSumEqPred, deriv_eq_of_diff_lem_4 K _ _ h, (K.bij.2 y hy).2.1]; simp
theorem tendsto_mem_lem_4 (hy : y ∈ D.X) : Tendsto K.pt (𝓝 (K.cd y)) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
  ⟨(K.matrix_linear_eq_lem_6810.1 _ (K.bij.2 y hy).1).continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 (K.bij.2 y hy).2.1)),
    (K.op.1.eventually_mem (K.bij.2 y hy).1).mono fun v h => (K.bij.1 v h).1⟩
theorem CoreArithmeticNs42.IsConvexMeasureExistsPred2 (h : CoreArithmeticNs42 φ f y) (hy : y ∈ D.X) : (fun v => f (K.pt v)) =ᶠ[𝓝 (K.cd y)] fun v => φ (K.B *ᵥ v) := by
  filter_upwards [(tendsto_mem_lem_4 K hy).eventually h.2, K.op.1.eventually_mem (K.bij.2 y hy).1] with v a b
  rw [a, ← (K.bij.2 _ (K.bij.1 v b).1).2.2, (K.bij.1 v b).2]
theorem core_arithmetic_iff_lem_150 (hy : y ∈ D.X) : IsMatrixLinearEventuallyPred26 D f y ↔ AnalyticAt ℂ (fun v => f (K.pt v)) (K.cd y) :=
  have e : ∀ x ∈ D.X, polynomial_rings_exists_lem_10 K (D.co D.y₀ x) = K.cd x := fun x h => by rw [← (K.bij.2 x h).2.2, core_arithmetic_eq_zero_lem_638]
  ⟨fun ⟨_, h⟩ => (h.1.comp_of_eq (matrix_linear_prop_of_mvpoly_poly_lem_16 K.B.mulVecLin _) (K.bij.2 y hy).2.2).congr (CoreArithmeticNs42.IsConvexMeasureExistsPred2 K h hy).symm,
    fun h => ⟨_, h.comp_of_eq ((polynomial_rings_exists_lem_10 K).analyticAt _) (e y hy), eventually_nhdsWithin_of_forall fun x hx =>
      congrArg f ((congrArg K.pt (e x hx)).trans (K.bij.2 x hx).2.1).symm⟩⟩
theorem polynomial_rings_eq_lem_1150 (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f y) (s : ℂ) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((core_arithmetic_iff_lem_150 K hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem core_arithmetic_mem_lem_896 (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : AnalyticAt ℂ (K.hat k f) (s, K.cd y)) : IsMatrixLinearEventuallyPred26 D f y :=
  (core_arithmetic_iff_lem_150 K hy).2 ((analyticAt_const.mul (h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).congr
    (.of_forall fun v => inv_mul_cancel_left₀ (pow_ne_zero k n) (f (K.pt v))))
theorem core_arithmetic_eq_lem_13920 (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f y) (s : ℂ) (z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) :
    val_iff_lem_160 K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * z.1) • f + K.IsHasSumEqPred k z.2 f) := by
  filter_upwards [continuousAt_snd.tendsto.eventually (((core_arithmetic_iff_lem_150 K hy).1 h).eventually_analyticAt.and
    (K.op.1.eventually_mem (K.bij.2 y hy).1))] with q ⟨a, b⟩
  obtain ⟨m, e⟩ := K.bij.1 _ b
  rw [CoreArithmeticNs812.hat, Pi.add_apply, deriv_eq_of_diff_lem_42 K m (e.symm ▸ a.differentiableAt), e]
  exact deriv_eq_of_diff_lem_4 K z q.1 a.differentiableAt
theorem matrix_eq_lem_2784 : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.matrixLinearDef_184.2.symm).trans (Matrix.map_mul (f := starRingEnd ℂ))),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (·.map (starRingEnd ℂ)) K.matrixLinearDef_184.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, N.CoreArithmeticNs322.matrix_eq_lem_994, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub, conj_I,
    conj_ofReal, map_inv₀, map_ofNat]
  ring
theorem matrix_det_eq_lem_140 (G : CoreArithmeticNs1920 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.detDef_26 G y = (K.A.map star * G * E D y * K.B.map star).det := by
  rw [PolynomialRingsNs280.detDef_26, (matrix_eq_lem_2784 K).1, show ∀ (A : Matrix (Fin K.N) _ ℂ) (B : Matrix _ (Fin K.N) ℂ), B * A * G * E D y * (B * A) + (1 - B * A) =
    1 + B * ((A * G * E D y * B - 1) * A) from fun A B => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      abel, det_one_add_mul_comm, Matrix.mul_assoc (_ - 1), (matrix_eq_lem_2784 K).2, mul_one, add_sub_cancel]
theorem core_arithmetic_mem_lem_1002 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (h : f ∈ D.IsNormAbsExistsPred8) : K.IsHasSumEqPred k Z f ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨𝓗, m, d, c, a⟩ := finrankDef_12 D K.toComplexAnalyticNs30
  have cg : ∀ f f' : IsMatrixDetPrimeExistsPred2 D, f ∈ D.IsNormAbsExistsPred8 → (∀ y ∈ D.X, f' y = f y) → f' ∈ D.IsNormAbsExistsPred8 := fun f f' ⟨⟨φ, a, b⟩, C, k, c⟩ e =>
    ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
  have F : (fun v => f (K.pt v)) ∈ 𝓗 := (m _).2 (cg _ _ h fun y hy => congrArg f (K.bij.2 y hy).2.1)
  have b : MatrixLinearNs2564 𝓗 fun v => D.e2 (-(K.B *ᵥ v)) *ᵥ Z := (MatrixLinearNs2564.e2 (MatrixLinearNs2564.mvpoly_poly_eq_lem_14 (v := fun v => K.B *ᵥ v) fun i =>
    matrixLinearDef_806 (fun j => 𝓗.algebraMap_mem (K.B i j)) c)).matrix_linear_eq_lem_120 (MatrixLinearNs2564.const _)
  have l : ∀ (v : Fin K.N → ℂ), v = ∑ i, v i • Pi.single i (1 : ℂ) := fun v => by ext j; simp [Pi.single_apply]
  refine cg _ _ ((m _).1 (sub_mem (matrixLinearDef_806 (f := fun i v => polynomial_rings_exists_lem_10 K (D.e2 (-(K.B *ᵥ v)) *ᵥ Z) i)
    (fun i => matrixLinearDef_806 (fun j => 𝓗.algebraMap_mem (K.A i j)) b) fun i => d _ F (Pi.single i 1)) (mul_mem (mul_mem
      (𝓗.algebraMap_mem k) (matrixLinearDef_806 b fun i => 𝓗.algebraMap_mem (tau_2 D (Pi.single i 1)))) F))) fun y hy => ?_
  rw [deriv_eq_of_diff_lem_42 K hy ((a f).1 h.1 _ (K.bij.2 y hy).1).differentiableAt, l (polynomial_rings_exists_lem_10 K _), map_sum, congrArg (tau_2 D) (matrix_linear_eq_of_mvpoly_poly_lem _), map_sum]
  simp [(K.bij.2 y hy).2.1]

variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
include artinGaloisDef_260
theorem witt_subspace_exists_lem_2 (h : D.pm D.y₀ *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((artinGaloisDef_260 D).2.2 _ mvpoly_poly_coeff_le_lem_62).2.1 _ h
theorem deriv_eq_lem_732 (z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) (p q : ℂ × (Fin K.N → ℂ)) {b : IsPolynomialRingsEqPred490 D.n ℂ} (hb : D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2 = b) :
    fderiv ℂ (K.V z) p q = (q.1 * (z.1 - tau_2 D b) + p.1 * tau_2 D (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b),
      -polynomial_rings_exists_lem_10 K (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b)) := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.matrix_linear_eq_lem_4996, abelian_heights_eq_of_ideal_prime_lem (core_arithmetic_eq_lem_176 K _) (core_arithmetic_eq_lem_176 K _), L.sum_eq_zero_lem_176]
  have t := det_eq_lem_342 c (witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)) (by rw [← L.matrix_linear_eq_lem_7480, ← mulVec_add, witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)])
    (by rw [← L.matrix_linear_eq_lem_7996, ← mulVec_sub, witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)])
  obtain ⟨w, hw⟩ : ∃ w, ∀ s : ℂ, D.e2 (-(K.B *ᵥ (p.2 + s • q.2))) *ᵥ z.2 = b + s • (s • w - ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b) := by
    refine ⟨((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2) *ᵥ z.2, fun s => ?_⟩
    rw [← hb, mulVec_mulVec z.2, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec, ← add_mulVec]
    congr 1
    simp only [PolynomialRingsNs280.e2, mulVec_add, mulVec_smul, L.matrix_linear_eq_lem_11984, L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, sq, mul_neg, neg_mul, neg_neg, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, c, CombinatoricsGraphNs1064.P.matrix_eq_lem_1374 c, mul_assoc, t]
    module
  generalize ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b = r at hw ⊢
  refine (N.CoreArithmeticNs322.deriv_eq_lem_6 (c := K.V z p) (ψ := fun s => (q.1 * (z.1 - tau_2 D (b + s • (s • w - r))) - p.1 * tau_2 D (s • w - r),
    polynomial_rings_exists_lem_10 K (s • w - r))) (core_arithmetic_eq_lem_13344 K z p).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [matrix_linear_eq_of_zmod_lem_94, matrix_linear_eq_of_zmod_lem_94, Prod.snd_add, Prod.smul_snd, hw, hb]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
  ring
theorem core_arithmetic_eq_lem_20922 (u z : ℂ × IsPolynomialRingsEqPred490 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    VectorField.lieBracket ℂ (K.V u) (K.V z) p = -K.V (0, ad D.L ℂ u.2 *ᵥ z.2) p := by
  have a := (artinGaloisDef_260 D).1 _ (witt_subspace_exists_lem_2 artinGaloisDef_260 (matrix_linear_eq_lem_8260 (core_arithmetic_eq_lem_176 K p.2)))
  rw [VectorField.lieBracket, deriv_eq_lem_732 K artinGaloisDef_260 z p _ rfl, deriv_eq_lem_732 K artinGaloisDef_260 u p _ rfl, matrix_linear_eq_of_zmod_lem_94, matrix_linear_eq_of_zmod_lem_94, matrix_linear_eq_of_zmod_lem_94, L.MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a.2]
  generalize D.e2 _ *ᵥ u.2 = a
  generalize D.e2 _ *ᵥ z.2 = b
  have q : ∀ a, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ a = D.pm D.y₀ *ᵥ a := fun a => by rw [← core_arithmetic_eq_lem_22218 K a, core_arithmetic_eq_lem_176]
  have z : ∀ a, D.pm D.y₀ *ᵥ (a - D.pm D.y₀ *ᵥ a) = 0 := fun a => by rw [mulVec_sub, q, sub_self]
  have e : ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b) + ad D.L ℂ (D.pm D.y₀ *ᵥ a) *ᵥ b -
      ad D.L ℂ (D.pm D.y₀ *ᵥ b) *ᵥ a := by
    rw [L.matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub, mulVec_sub, abelian_heights_eq_of_ideal_prime_lem (q a) (q b), L.matrix_eq_lem_1910 a (_ *ᵥ b)]
    abel
  have e1 : polynomial_rings_exists_lem_10 K (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := abelianHeightsDef_700 K (by
    rw [mulVec_mulVec, ← show D.pm D.y₀ * _ * D.pm D.y₀ = D.pm D.y₀ * _ from N.CoreArithmeticNs322.core_arithmetic_eq_lem_21722 (N.CoreArithmeticNs322.convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62) (z a),
      ← mulVec_mulVec, z, mulVec_zero])
  have e2 : tau_2 D (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := by
    have k : ∀ A B : CoreArithmeticNs1920 D.n ℂ, D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * (B * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) = B * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ →
        (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * (A * B)).trace = (A * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * (B * D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).trace := fun A B h => by
      rw [trace_mul_comm, mul_assoc, mul_assoc, h]
    show (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * ad D.L ℂ _).trace = 0
    rw [L.matrix_linear_eq_lem_4996, mul_sub, trace_sub, k _ _ (IsCoreArithmeticLePred342 mvpoly_poly_coeff_le_lem_62 (z a)), k _ _ (IsCoreArithmeticLePred342 mvpoly_poly_coeff_le_lem_62 (z b)), trace_mul_comm, sub_self]
  simp only [core_arithmetic_eq_lem_22218]
  rw [e, map_sub, map_add, map_sub, map_add, e1, e2]
  exact Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring) (by simp only [Prod.snd_sub, Prod.snd_neg]; abel)

variable (ch : PolynomialRingsMapsNs)
include ch
theorem core_arithmetic_eq_lem_12262 (hy : y ∈ D.X) : tau_2 D (D.e2 (-D.co D.y₀ y) *ᵥ Z) = la D Z (D.co D.y₀ y) := by
  have i := artin_galois_iff_lem_460 ch hy
  show (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * ad D.L ℂ _).trace = _
  rw [L.MatrixLinearNs2814.matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_110 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).1 (mul_eq_one_comm.1 i)).2 i, ← mul_assoc, ← mul_assoc,
    CombinatoricsGraphNs1064.P.poly_prop_of_coeff_lem_4 mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_8260 (core_arithmetic_eq_of_prime_lem_4 ch hy)), la, ← mul_assoc, trace_mul_comm _ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀), ← mul_assoc, ← mul_assoc, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]
theorem core_arithmetic_eq_lem_16608 (hy : y ∈ D.X) (h : CoreArithmeticNs42 φ f y) : K.IsHasSumEqPred k Z f y = T D k Z φ (D.co D.y₀ y) := by
  have e := (K.bij.2 y hy).2.2
  have d := (e ▸ h.1.differentiableAt.hasFDerivAt :).comp (K.cd y)
    (LinearMap.toContinuousLinearMap K.B.mulVecLin).hasFDerivAt
  rw [deriv_eq_of_diff_lem_42 K hy ((core_arithmetic_iff_lem_150 K hy).1 ⟨_, h⟩).differentiableAt, (h.IsConvexMeasureExistsPred2 K hy).fderiv_eq, T, V, ← core_arithmetic_eq_lem_22218 K, ← core_arithmetic_eq_lem_12262 artinGaloisDef_260 ch hy,
    h.self hy, ← e]
  exact congrArg (· - _) (DFunLike.congr_fun d.fderiv _)
omit K in
theorem val_le_lem_110 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) : IsLogHeightSeparableExistsPred := fun D K => by
  refine ⟨core_arithmetic_eq_lem_13344 K, fun p => ⟨⟨fun u z => ?_, fun c z => ?_⟩, fun v => (diff_deriv_eq_zero_lem_2 K 0 v p).trans (by rw [mul_zero])⟩,
    fun u z p F a => ?_, fun _ _ _ => core_arithmetic_mem_lem_1002 K finrankDef_12, fun y hy => ⟨fun g => matrix_det_eq_lem_140 K g y, fun s => ⟨fun Z h => ?_,
      fun k f => ⟨fun n => ⟨fun h => polynomial_rings_eq_lem_1150 K hy h s, core_arithmetic_mem_lem_896 K hy n⟩, fun h => core_arithmetic_eq_lem_13920 K hy h s⟩⟩⟩⟩
  · simp only [matrix_linear_eq_of_zmod_lem_94, Prod.fst_add, Prod.snd_add, mulVec_add, map_add, Prod.mk_add_mk]
    exact Prod.ext (by ring) rfl
  · simp only [matrix_linear_eq_of_zmod_lem_94, Prod.smul_fst, Prod.smul_snd, mulVec_smul, map_smul, Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) rfl
  · refine (VectorField.fderiv_apply_lieBracket a.contDiffAt le_top (core_arithmetic_eq_lem_13344 K z p).differentiableAt
      (core_arithmetic_eq_lem_13344 K u p).differentiableAt).symm.trans ?_
    rw [core_arithmetic_eq_lem_20922 K artinGaloisDef_260, map_neg]; rfl
  · obtain ⟨c1, c2⟩ := matrix_linear_prop_of_matrix_lem (RingHom.id ℂ) mvpoly_poly_coeff_le_lem_62 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).1 (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy) (D.e2 (-D.co D.y₀ y) *ᵥ Z)
    rw [show E D y *ᵥ (RingHom.id ℂ ∘ (D.e2 (-D.co D.y₀ y) *ᵥ Z)) = Z from (mulVec_mulVec Z (E D y) (D.e2 (-D.co D.y₀ y))).trans (by
      rw [mul_eq_one_comm.1 (artin_galois_iff_lem_460 ch hy), one_mulVec])] at c1 c2
    rw [matrix_linear_eq_of_zmod_lem_94, matrix_linear_eq_of_zmod_lem_94, (K.bij.2 y hy).2.2, abelianHeightsDef_700 K (c1.2 h), ← c2 (c1.2 h), mulVec_zero, map_zero, map_zero, sub_zero, zero_sub]
    rfl
omit ch K in
theorem sum_eq_lem_1126 (hy : y ∈ D.X) (a : MatrixLinearNs34 D G) (t : IsTensorLiouvilleMemPred2 D G y y') : matrix_linear_eq_lem_120 D G y = y' :=
  (((artinGaloisDef_260 D).2.2 _ hy).2.2.2 _ _ a t).1 _ (Classical.epsilon_spec ⟨y', t⟩)
omit K in
theorem artinGaloisDef_132 (IsNormAbsLtPred : N.IsAbsExistsPred366) : IsArtinGaloisEqPred1432 := fun D K G a y hy y' t => by
  have t1 : Tendsto (fun b : CoreArithmeticNs1920 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℝ => b.1 * E D b.2) (𝓝 G ×ˢ 𝓝[D.X] y) (𝓝 (G * E D y)) :=
    tendsto_fst.mul (((MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 analyticAt_id)).matrix_linear_eq_lem_6810.continuousAt.tendsto.comp (tendsto_eventually_lem_40 ch hy)).comp tendsto_snd)
  refine ⟨sum_eq_lem_1126 artinGaloisDef_260 hy a t, fun O hO => ?_, ?_, fun k f ⟨φ, h⟩ => ?_⟩
  · obtain ⟨Ψ, -, -, q⟩ := zmodZmodDef_10 ch artinGaloisDef_260 IsNormAbsLtPred (matrix_linear_eq_lem_2506 a (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).1) ((polynomial_rings_mem_of_separable_val_lem ch artinGaloisDef_260 hy a).1 t)
    filter_upwards [t1.eventually (q O hO), tendsto_snd.eventually eventually_mem_nhdsWithin] with b r m a'
    obtain ⟨z, o, s, -⟩ := r (matrix_linear_eq_lem_2506 a' (artin_galois_eq_lem_7100 ch artinGaloisDef_260 m).1)
    rw [← polynomial_rings_mem_of_separable_val_lem ch artinGaloisDef_260 m a'] at s
    rw [sum_eq_lem_1126 artinGaloisDef_260 m a' s]
    exact ⟨s, o⟩
  · have c : Continuous fun M : CoreArithmeticNs1920 D.n ℂ => D.detDef_26 M D.y₀ := ((((continuous_const.mul continuous_id).mul continuous_const).mul
      continuous_const).add continuous_const).matrix_det
    rw [core_arithmetic_eq_lem_23220]
    exact ((c.tendsto _).comp t1).congr fun b => (core_arithmetic_eq_lem_23220 _ _).symm
  obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := arithmeticAction ch artinGaloisDef_260 IsNormAbsLtPred hy a t
  have e : ψ (D.co D.y₀ y) = D.co D.y₀ y' := by
    obtain ⟨z, -, s, e⟩ := (p2 _ univ_mem).self_of_nhdsWithin hy
    rw [← e, ← sum_eq_lem_1126 artinGaloisDef_260 hy a s, sum_eq_lem_1126 artinGaloisDef_260 hy a t]
  have j := core_arithmetic_eq_lem_16368 (p := D.co D.y₀ y) ((PolynomialRingsRingNs.const G).mul (MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 analyticAt_id))) D.y₀
  have n := has_deriv_ne_zero_lem ch artinGaloisDef_260 hy a t
  have n' := (core_arithmetic_eq_lem_23220 G y).symm.trans_ne n
  have u := h.1.comp_of_eq p1 e
  have R : CoreArithmeticNs42 (fun ξ => φ (ψ ξ) / D.detDef_26 (G * D.e2 ξ) D.y₀ ^ k) (diff_on_diff_eq_lem_22 D G k f) y := ⟨u.div (j.pow k) (pow_ne_zero k n'), by
    filter_upwards [p2 _ h.2, self_mem_nhdsWithin] with x ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ hx
    rw [diff_on_diff_eq_lem_22, sum_eq_lem_1126 artinGaloisDef_260 hx a matrix_linear_ne_zero_lem_38, ← matrix_linear_mem_lem_616, ← core_arithmetic_eq_lem_23220]
    exact congrArg (· / _) matrix_linear_mem_lem_1776⟩
  refine ⟨⟨_, R⟩, fun Z => ?_⟩
  have d : fderiv ℂ (fun ξ => φ (ψ ξ)) (D.co D.y₀ y) (V D Z (D.co D.y₀ y)) =
      fderiv ℂ φ (D.co D.y₀ y') (V D (G *ᵥ Z) (D.co D.y₀ y')) := by
    rw [← (core_arithmetic_ne_zero_lem_70 Z).1, ← e]
    exact DFunLike.congr_fun (fderiv_comp _ ((congrArg (DifferentiableAt ℂ φ) e).mpr h.1.differentiableAt) p1.differentiableAt) _
  rw [core_arithmetic_eq_lem_16608 K artinGaloisDef_260 ch hy R, diff_on_diff_eq_lem_22, sum_eq_lem_1126 artinGaloisDef_260 hy a t, core_arithmetic_eq_lem_16608 K artinGaloisDef_260 ch t.1 h, T, T, mvpoly_poly_ne_zero_lem_320 (u := fun ξ => φ (ψ ξ))
    (j := fun ξ => D.detDef_26 (G * D.e2 ξ) D.y₀) u.differentiableAt j.differentiableAt n', d, (core_arithmetic_ne_zero_lem_70 Z).2, ← core_arithmetic_eq_lem_23220, e,
    mul_div_cancel_right₀ _ n]
  ring

end PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
