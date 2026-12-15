import Proofs.MatrixLinear.MatrixLinearNs984MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104
open Matrix Complex Filter Topology MatrixLinearNs642.B PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144 PureShimura.ComplexAnalyticNs6.MatrixLinearNs984

section
variable {N : ℕ}
def core_arithmetic_eq_lem_17920 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of (Fin.cons (Fin.cons a r) fun p => Fin.cons 0 (M p))
lemma det_sum_mem_of_matrix_lem_6 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : (core_arithmetic_eq_lem_17920 a r M).det = a * M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => by
    rw [show core_arithmetic_eq_lem_17920 a r M p.succ 0 = 0 from rfl, mul_zero, zero_mul], add_zero]
  exact congrArg (· * M.det) (one_mul a)
def deriv_dvd_lem (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (x i) fun p => l i (Pi.single p 1)
lemma complex_analytic_eq_of_matrix_lem_42 (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) (a : ℂ) (r : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    deriv_dvd_lem x l * core_arithmetic_eq_lem_17920 a r M = of fun i => Fin.cons (x i * a) fun q => x i * r q + l i (M *ᵥ Pi.single q 1) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ((congrArg _ (Finset.sum_eq_zero fun p _ => mul_zero _)).trans (add_zero _))
    (fun q => congrArg (x i * r q + ·) ?_) j
  rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mulVec_single_one]
  exact mul_comm _ _
lemma matrix_det_eq_lem_94 {x x' : Fin (N + 1) → ℂ} {l l' : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {s : ℂ} {μ : (Fin N → ℂ) → ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (a : ∀ i, x' i = s * x i) (b : ∀ i w, l' i (M *ᵥ w) = s * l i w + x i * μ w) :
    (deriv_dvd_lem x' l').det * M.det = s ^ (N + 1) * (deriv_dvd_lem x l).det := by
  have : deriv_dvd_lem x' l' * core_arithmetic_eq_lem_17920 1 0 M = deriv_dvd_lem x l * core_arithmetic_eq_lem_17920 s (fun q => μ (Pi.single q 1)) (s • 1) := by
    rw [complex_analytic_eq_of_matrix_lem_42, complex_analytic_eq_of_matrix_lem_42]
    refine congrArg of (funext fun i => congrArg₂ _ (by rw [a, mul_one, mul_comm]) (funext fun q => ?_))
    rw [b, smul_mulVec, one_mulVec, map_smul, Pi.zero_apply, mul_zero, zero_add, add_comm, smul_eq_mul]
  have := congrArg det this
  rw [det_mul, det_mul, det_sum_mem_of_matrix_lem_6, det_sum_mem_of_matrix_lem_6, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [this]; ring
end

variable {D : PolynomialRingsNs280}
variable (D) in
def matrixLinearDef_2 : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ := toBilin' (matrix_linear_mem_lem_2370 D.L ℂ)
lemma complex_analytic_eq_lem_162 (S T : CoreArithmeticNs1920 D.n ℂ) (x y : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_2 D (S *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Sᵀ * matrix_linear_mem_lem_2370 D.L ℂ * T) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  exact toBilin'_apply' _ _ _
lemma complex_analytic_eq_lem_522 (a x y : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_2 D x (ad D.L ℂ a *ᵥ y) = -matrixLinearDef_2 D (ad D.L ℂ a *ᵥ x) y := by
  have e := complex_analytic_eq_lem_162 1 (ad D.L ℂ a) x y
  have e' := complex_analytic_eq_lem_162 (ad D.L ℂ a) 1 x y
  rw [one_mulVec] at e e'
  rw [e, e', transpose_one, one_mul, mul_one, eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 a), neg_mulVec, dotProduct_neg, neg_neg]
lemma complex_analytic_eq_lem_216 (y : IsPolynomialRingsEqPred490 D.n ℝ) (x x' : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_2 D x (D.pm y *ᵥ x') = matrixLinearDef_2 D (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x) x' := by
  simp only [matrix_eq_lem_818, core_arithmetic_mem_lem_1142, PolynomialRingsNs280.artinGaloisDef_152, map_smul, map_sub, map_add, map_neg, complex_analytic_eq_lem_522, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul]
  ring
lemma matrix_eq_lem_1512 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_10 (artinGaloisDef_1108 ℝ γ *ᵥ y) = artinGaloisDef_1108 ℂ γ *ᵥ mvpoly_poly_eq_lem_10 y := funext fun i => by
  simp [mvpoly_poly_eq_lem_10, mulVec, dotProduct]
lemma core_arithmetic_mem_lem_1202 {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : f ∈ D.IsNormAbsExistsPred8) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.IsNormAbsExistsPred8 :=
  let ⟨⟨φ, a, b⟩, C, k, d⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ d y hy⟩

variable (c : ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244)
lemma matrix_linear_eq_zero_lem_130 (w : Fin c.N → ℂ) : D.artinGaloisDef_152 D.y₀ *ᵥ c.B *ᵥ w = -I • c.B *ᵥ w := by
  rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact core_arithmetic_eq_lem_19226 D.mem _
include hc ce

lemma submodule_abs_le_of_matrix_lem (x : IsPolynomialRingsEqPred490 D.n ℂ) : ∃ w, c.B *ᵥ w = D.pm D.y₀ *ᵥ x := by
  have e := core_arithmetic_eq_lem_19226 D.mem x
  generalize D.pm D.y₀ *ᵥ x = ξ at *
  obtain ⟨t, t0, h⟩ := ((show Tendsto (fun t : ℝ => t • coreArithmeticDef_1744 _ ξ) (𝓝 0) (𝓝 0) from
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)).eventually (complex_analytic_eventually_lem_18 D.mem (complex_analytic_eventually_lem_46 D.mem))).exists_gt
  have h := h (Submodule.smul_mem _ _ (core_arithmetic_mem_lem_522 e).1)
  have := (c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)).2.2.trans ((ce D _ matrix_linear_mem_lem_1022).2.2 _ h).1
  rw [← map_smul, (core_arithmetic_mem_lem_522 (L := D.L) (J := D.y₀) (ξ := t • ξ) (by
    rw [mulVec_smul, show ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ ξ = _ from e, smul_comm])).2] at this
  exact ⟨t⁻¹ • _, by rw [mulVec_smul, this, inv_smul_smul₀ t0.ne']⟩

variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include h
lemma mvpoly_poly_eq_lem_28 {u : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 (c.pt v) *ᵥ u = I • u) (w : Fin c.N → ℂ) :
    matrixLinearDef_2 D u (mvpoly_poly_eq_lem_10 (fderiv ℝ c.pt v w)) = I * matrixLinearDef_2 D u (c.B *ᵥ w) := by
  have k := congrArg (matrixLinearDef_2 D u) (abelian_heights_lt_lem_46 hc ce c.B (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt
    ((c.op.1.eventually_mem h).mono fun x hx => ⟨(c.bij.1 x hx).1, matrix_linear_eq_lem_13114 c hx⟩) rfl w)
  have r := (rel hc ce matrix_linear_mem_lem_1022 (c.bij.1 v h).1).2
  rw [matrix_linear_eq_lem_13114 c h] at r
  have z : ad D.L ℂ _ *ᵥ u = 0 := polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I
    (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 (c.bij.1 v h).1)) (shift r) e
  have e : ad D.L ℂ (mvpoly_poly_eq_lem_10 (c.pt v)) *ᵥ u = I • u := e
  rw [matrix_linear_eq_lem_13338, map_sub, sub_mulVec, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, e, sub_eq_zero] at z
  rw [matrix_eq_lem_1910 (c.B *ᵥ w)] at k
  simp only [map_add, map_sub, map_neg, map_smul, complex_analytic_eq_lem_522, ← z, e, LinearMap.smul_apply, smul_eq_mul] at k
  linear_combination (I / 2) * k + (matrixLinearDef_2 D u (mvpoly_poly_eq_lem_10 (fderiv ℝ c.pt v w)) - I * matrixLinearDef_2 D u (c.B *ᵥ w)) * I_mul_I

lemma matrixDef_10 {η : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 D.y₀ *ᵥ η = I • η) :
    D.artinGaloisDef_152 (c.pt v) *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • D.e2 (c.B *ᵥ v) *ᵥ η := by
  have r := (rel hc ce matrix_linear_mem_lem_1022 (c.bij.1 v h).1).2
  rw [matrix_linear_eq_lem_13114 c h] at r
  have s := shift (matrix_linear_eq_zero_lem_130 c v)
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ η = 0 :=
    complexAnalyticDef_128 (E := (D.artinGaloisDef_152 D.y₀).mulVecLin) (W := (ad D.L ℂ (c.B *ᵥ v)).mulVecLin) artinGaloisDef_232 (convexMeasureDef_696 D.mem) s η
  have e : ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ η = I • η := e
  refine linear_recurrence_eq_lem_486 (E := (D.artinGaloisDef_152 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 (c.bij.1 v h).1))
    (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, matrix_linear_eq_lem_13338 (_ - _), map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.artinGaloisDef_152 (c.pt v) *ᵥ _)) ?_
  simp only [← matrix_linear_eq_lem_13338, PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module

theorem matrix_linear_eq_lem_128 {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) : D.detDef_26 (artinGaloisDef_1108 ℂ γ) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction γ (c.pt v))) v).toLinearMap).det = 1 := by
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 _ (polynomial_rings_mem_lem_578 g (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (arithmeticAction γ (c.pt v))) v
    (c.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt
    ((c.artin_galois_prop_lem_1672 γ g v h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap (artinGaloisDef_1108 ℝ γ).mulVecLin).hasFDerivAt.comp v
        (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (polynomial_rings_mem_lem_578 g (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction γ (c.pt v))) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (arithmeticAction γ (c.pt v))) (A *ᵥ w) = artinGaloisDef_1108 ℝ γ *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have matrix_linear_eq_lem_9940 : ∀ η w, D.artinGaloisDef_152 D.y₀ *ᵥ η = I • η →
      matrixLinearDef_2 D (artinGaloisDef_1108 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = matrixLinearDef_2 D η (c.B *ᵥ w) := fun η w e => by
    have f := matrixDef_10 c hc ce h e
    have p := mvpoly_poly_eq_lem_28 c hc ce m1 (u := artinGaloisDef_1108 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [log_sum_prod_exists_lem, PolynomialRingsNs280.artinGaloisDef_152, arithmeticAction, matrix_eq_lem_1512, mulVec_mulVec, ← matrix_linear_eq_lem_11240 g, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) artinGaloisDef_232
      (convexMeasureDef_696 D.mem) (shift (matrix_linear_eq_zero_lem_130 c v)) (matrix_linear_eq_zero_lem_130 c w)
    have z' : ∀ x, matrixLinearDef_2 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_analytic_eq_lem_522, z, map_zero]
    rw [e2, matrix_eq_lem_1512, complex_analytic_eq_lem_162, det_ne_zero_lem_166 g, ← toBilin'_apply'] at p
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
  have k : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * artinGaloisDef_1108 ℂ γ * D.e2 (c.B *ᵥ v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ *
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

omit h c in
theorem polynomial_rings_eq_lem_2490 (finrankDef_12 : ArtinGaloisStruct8) : IsMatrixDetDerivEqPred := fun D c M k f hf => by
  obtain ⟨𝓗, h1, h2, -, h3⟩ := finrankDef_12 D c
  have m : ∀ i, (fun v => f i (c.pt v)) ∈ 𝓗 := fun i =>
    (h1 _).2 (core_arithmetic_mem_lem_1202 (hf i).1 fun y hy => congrArg (f i) (c.bij.2 y hy).2.1)
  have matrix_linear_eq_lem_6810 : ∀ i, AnalyticOnNhd ℂ (fun v => f i (c.pt v)) c.Ω := fun i => (h3 _).1 (hf i).1.1
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · let W : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) 𝓗 :=
      of fun i => Fin.cons ⟨_, m i⟩ fun p => ⟨_, h2 _ (m i) (Pi.single p 1)⟩
    refine core_arithmetic_mem_lem_1202 ((h1 _).1 W.det.2) fun y hy => Eq.trans (congrArg det (Matrix.ext fun i j => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (c.cd y)).comp 𝓗.val.toRingHom) W).symm
    exact Fin.cases (congrArg (f i) (c.bij.2 y hy).2.1.symm) (fun _ => rfl) j
  have g := combinatorics_graph_le_lem_676 hγ
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have derivMvpolyPolyDef_2 : AnalyticAt ℂ (fun v => D.detDef_26 (artinGaloisDef_1108 ℂ γ) (c.pt v) ^ k) v := by
    have a : ComplexAnalyticNs176 ℂ (fun v => ad D.L ℂ (c.B *ᵥ v)) v := .ad D.L (matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin v)
    refine ((((((ComplexAnalyticNs176.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * artinGaloisDef_1108 ℂ γ)).mul (((ComplexAnalyticNs176.const 1).add a).add (a.cont_measurable_norm_eq_lem.smul (2 : ℂ)⁻¹))).mul
      (.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).add (.const (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).det.congr
        ((c.op.1.eventually_mem h).mono fun x hx => ?_)).pow k :)
    beta_reduce
    rw [PolynomialRingsNs280.detDef_26, matrix_linear_eq_lem_13114 c hx, PolynomialRingsNs280.e2]
  have e := matrix_det_eq_lem_94 (x := fun i => f i (c.pt v)) (x' := fun i => f i (arithmeticAction γ (c.pt v)))
    (l := fun i => fderiv ℂ (fun v => f i (c.pt v)) v)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd (arithmeticAction γ (c.pt v))))
    (μ := fderiv ℂ (fun v => D.detDef_26 (artinGaloisDef_1108 ℂ γ) (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction γ (c.pt v))) v).toLinearMap)
    (fun i => (hf i).2 γ hγ _ hy) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) (f := fun v => c.cd (arithmeticAction γ (c.pt v))) v
        (matrix_linear_eq_lem_6810 i _ (c.bij.2 _ (polynomial_rings_mem_lem_578 g hy)).1).differentiableAt.hasFDerivAt
        (c.artin_galois_prop_lem_1672 γ g v h).differentiableAt.hasFDerivAt).unique
          ((derivMvpolyPolyDef_2.differentiableAt.hasFDerivAt.mul (matrix_linear_eq_lem_6810 i v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            ((c.op.1.eventually_mem h).mono fun x hx => (congrArg (f i) (c.bij.2 _ (polynomial_rings_mem_lem_578 g (c.bij.1 x hx).1)).2.1).trans
              ((hf i).2 γ hγ _ (c.bij.1 x hx).1))))
  have j := matrix_linear_eq_lem_128 c hc ce h g
  beta_reduce
  rw [(c.bij.1 v h).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc]
  exact ((congrArg _ e.symm).trans ((mul_left_comm _ _ _).trans ((congrArg _ j).trans (mul_one _)))).symm

end PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104
