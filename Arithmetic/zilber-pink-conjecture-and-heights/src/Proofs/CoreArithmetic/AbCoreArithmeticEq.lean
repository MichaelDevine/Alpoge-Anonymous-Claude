import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.Ab
open Matrix Complex Filter Topology MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {y : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℝ} {v : Fin c.N → ℂ}

theorem core_arithmetic_eq_lem_6354 (h : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℂ) : D.pm y *ᵥ D.pm y *ᵥ x = D.pm y *ᵥ x := ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_17600 (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_19226 (IsConvexMeasureExistsPred2 h) x)
theorem core_arithmetic_eq_lem_11372 (a : N.MatrixLinearNs34 D g) (y : IsPolynomialRingsEqPred490 D.n ℝ) : g.map ofReal * D.artinGaloisDef_152 y = D.artinGaloisDef_152 (g *ᵥ y) * g.map ofReal := by
  have := congrArg ofRealHom.mapMatrix (a.2 y)
  rw [map_mul, map_mul] at this
  rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_400, L.matrix_eq_lem_400]
  exact this
theorem matrix_det_eq_lem_186 (a : N.MatrixLinearNs34 D g) : N.MatrixLinearNs34 D (g.map ofReal) :=
  ⟨(isUnit_iff_isUnit_det _).1 (((isUnit_iff_isUnit_det g).2 a.1).map ofRealHom.mapMatrix), fun x => by
    rw [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 x, mulVec_add, mulVec_smul, ← L.matrix_linear_eq_of_matrix_lem_1158, ← L.matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, map_add, map_add, map_smul, map_smul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg₂ (· + I • ·) (core_arithmetic_eq_lem_11372 a _) (core_arithmetic_eq_lem_11372 a _)⟩
theorem matrix_eq_lem_1880 (a : N.MatrixLinearNs34 D g) (y : IsPolynomialRingsEqPred490 D.n ℝ) : g.map ofReal * D.pm y = D.pm (g *ᵥ y) * g.map ofReal := by
  simp only [PolynomialRingsNs280.pm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, core_arithmetic_eq_lem_11372 a, (SemiconjBy.pow_right (core_arithmetic_eq_lem_11372 a y) 2).eq]
theorem core_arithmetic_eq_lem_160 (R : Type) [Field R] [CharZero R] {α : CoreArithmeticNs1920 D.n ℚ} {γ δ : matrixLinearDef_768 D.n} (e : submoduleDef_162 δ * α = α * submoduleDef_162 γ) :
    artinGaloisDef_1108 R δ * α.map (Rat.cast : ℚ → R) = α.map (Rat.cast : ℚ → R) * artinGaloisDef_1108 R γ := by
  have k : ∀ γ : matrixLinearDef_768 D.n, (Rat.castHom R).mapMatrix (submoduleDef_162 γ) = artinGaloisDef_1108 R γ := fun γ => Matrix.ext fun i j => Rat.cast_intCast _
  have := congrArg (Rat.castHom R).mapMatrix e
  rw [map_mul, map_mul, k, k] at this
  exact this

include hc ce
theorem matrix_linear_exists_lem (h : y ∈ D.X) : ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * (D.pm y * c.B) = 1 ∧ D.pm y * c.B * G = D.pm y := by
  obtain ⟨F, hF⟩ := (D.pm y * c.B).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e =>
    c.op.2.2.2.1 ((ComplexAnalyticNs6.WittSubspaceNs1056.trans hc ce mvpoly_poly_coeff_le_lem_62 h (ComplexAnalyticNs6.ComplexAnalyticNs104.matrix_linear_eq_zero_lem_130 c w) ((mulVec_mulVec _ _ _).trans e)).trans (mulVec_zero _).symm))
  have e : ∀ w, F (D.pm y *ᵥ c.B *ᵥ w) = w := fun w => by rw [mulVec_mulVec]; exact LinearMap.congr_fun hF w
  refine ⟨LinearMap.toMatrix' F * D.pm y, ext_iff_mulVec.2 fun w => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, core_arithmetic_eq_lem_6354 h, e, one_mulVec]
  · obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (ComplexAnalyticNs6.WittSubspaceNs1056.lin_indep_det_exists_of_matrix_lem hc ce mvpoly_poly_coeff_le_lem_62 h).isUnit) x
    obtain ⟨w, a⟩ := ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c hc ce z
    have : D.pm y *ᵥ x = D.pm y *ᵥ c.B *ᵥ w := by
      rw [← hz]
      simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub, core_arithmetic_eq_lem_6354 h, a, sub_self, add_zero]
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, this, e]

theorem lam (h : v ∈ c.Ω) (w : Fin c.N → ℂ) :
    D.pm (c.pt v) *ᵥ mvpoly_poly_eq_lem_10 (fderiv ℝ c.pt v w) = I • D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_eq_lem_170 (D := D))) (dotProduct_eq _ _ fun u => ?_)
  rw [dotProduct_comm, dotProduct_comm _ u, ← toBilin'_apply', ← toBilin'_apply']
  change ComplexAnalyticNs6.ComplexAnalyticNs104.matrixLinearDef_2 D _ _ = ComplexAnalyticNs6.ComplexAnalyticNs104.matrixLinearDef_2 D _ _
  rw [map_smul, ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216, ComplexAnalyticNs6.ComplexAnalyticNs104.mvpoly_poly_eq_lem_28 c hc ce h (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_9828 (IsConvexMeasureExistsPred2 (c.bij.1 v h).1) u), smul_eq_mul]

theorem deriv_sum_eq_of_coeff_lem (a : CoreArithmeticNs1730 D g) (h : v ∈ c.Ω) {G : Matrix (Fin c.N) (Fin D.n) ℂ} (e : G * (D.pm (g *ᵥ c.pt v) * c.B) = 1) :
    HasFDerivAt (fun v => c.cd (g *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  have m := fun x (hx : x ∈ c.Ω) => a.2 _ (c.bij.1 x hx).1
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.restrictScalars ℝ) _).comp
      (ComplexAnalyticNs6.ComplexAnalyticNs144.tensor_liouville_eq_lem_346 hc ce mvpoly_poly_coeff_le_lem_62 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v
    (c.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w)
  rw [e2, log_sum_prod_exists_lem, L.matrix_linear_eq_of_matrix_lem_1158, mulVec_mulVec, ← matrix_eq_lem_1880 a.1, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]

theorem abelian_heights_lt_lem_46 (a : CoreArithmeticNs1730 D g) : DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v h =>
  let ⟨_, e, _⟩ := matrix_linear_exists_lem c hc ce (a.2 _ (c.bij.1 v h).1)
  (deriv_sum_eq_of_coeff_lem c hc ce a h e).differentiableAt.differentiableWithinAt

include c in
theorem core_arithmetic_mem_lem_486 (h : CoreArithmeticNs1730 D g) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : f ∈ D.IsNormAbsExistsPred8) : (fun y => f (g *ᵥ y)) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (core_arithmetic_eq_lem_15176 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(polynomial_rings_iff_lem_422 c).2 ((((polynomial_rings_iff_lem_422 c).1 a).comp (abelian_heights_lt_lem_46 c hc ce h) fun v core_arithmetic_eq_lem_15176 => (mm v core_arithmetic_eq_lem_15176).1).congr
    fun v core_arithmetic_eq_lem_15176 => congrArg f (mm v core_arithmetic_eq_lem_15176).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem idealIdealDef (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cm : IsMatrixExistsPred68) : SL := fun D α h => by
  have a : CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 α) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bij_subset_lem h).1.1),
    L.submodule_abs_mem_lem_16 h.2.2⟩, h.2.2.2⟩
  have q : (submoduleMatrixMatrixDef_2 α).map ofReal = α.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j => ofReal_ratCast _
  have u := matrix_det_eq_lem_186 a.1
  have z := fun y hy => (cn D).1 _ u y hy _ (((cn D).2.1 _ a).2 y hy)
  rw [q] at u z
  refine ⟨fun M p => ?_, fun c y hy => ⟨(z y hy).1, AnalyticAt.pi fun p => ?_, fun e => ?_⟩⟩
  · obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
    obtain ⟨M', p', -, b⟩ := (cm D D α h).2 M p
    refine ⟨M', p', fun k f m => ⟨core_arithmetic_mem_lem_1202 (core_arithmetic_mem_lem_486 c hc ce a ((CoreArithmeticNs3660 D).mul_mem m.1 ((CoreArithmeticNs3660 D).pow_mem
      (det_norm_ne_zero_lem cn (α.map (Rat.cast : ℚ → ℂ))⁻¹) k))) fun y hy => ?_, fun γ i y hy => ?_⟩⟩
    · have e := (z y hy).2.1 (α.map (Rat.cast : ℚ → ℂ))⁻¹
      rw [nonsing_inv_mul _ u.1, core_arithmetic_eq_lem_21562 cn hy] at e
      beta_reduce
      rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
    · obtain ⟨δ, i', e⟩ := b γ i
      have e1 := (z y hy).2.1 (IsAbsPropPred2 D δ)
      have e2 : submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction γ y = arithmeticAction δ (submoduleMatrixMatrixDef_2 α *ᵥ y) :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (core_arithmetic_eq_lem_160 ℝ e).symm).trans (mulVec_mulVec _ _ _).symm)
      rw [show IsAbsPropPred2 D δ * _ = _ * IsAbsPropPred2 D γ from core_arithmetic_eq_lem_160 ℂ e, (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) hy).2.1] at e1
      beta_reduce
      rw [e2, m.2 δ i' _ (a.2 y hy), ← IsAbsPropPred2, ← IsAbsPropPred2, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (z _ (polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) hy)).1) (pow_ne_zero _ (z y hy).1), mul_right_comm, ← mul_pow, ← e1,
        mul_pow]
      ring
  · obtain ⟨-, -, -, -, m⟩ := finrankDef_12 D c
    exact (m fun y => c.cd (submoduleMatrixMatrixDef_2 α *ᵥ y) p).1 ((polynomial_rings_iff_lem_422 c).2 (differentiableOn_pi.1 (abelian_heights_lt_lem_46 c hc ce a) p)) _ (c.bij.2 y hy).1
  · obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 y hy
    obtain ⟨G, g1, g2⟩ := matrix_linear_exists_lem c hc ce hy
    rw [(deriv_sum_eq_of_coeff_lem c hc ce a m1 (G := G) (by rw [log_sum_prod_exists_lem, e, g1])).fderiv, log_sum_prod_exists_lem, q]
    exact Eq.trans (b := (G * (α.map (Rat.cast : ℚ → ℂ) * (D.pm y * c.B))).trace)
      (Finset.sum_congr rfl fun p _ => congrFun (mulVec_single_one _ p) p)
      ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, g2]))

end PureShimura.MatrixLinearNs806.Ab
