import Proofs.ComplexAnalytic.MatrixLinearNs14ComplexAnalyticNs58
import Proofs.PolynomialRings.PAbsEqZero

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs14.G
open Matrix Complex Filter Topology PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920 det_sum_mem_of_matrix_lem_6)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)

def mvpoly_poly_det_exists_lem_2 {a b : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) : R := if h : b = a then (M.submatrix (Fin.cast h) id).det else 0
theorem matrix_linear_lt_lem_268 {a : ℕ} (M : CoreArithmeticNs1920 a ℂ) : mvpoly_poly_det_exists_lem_2 M = M.det := dif_pos rfl
theorem matrix_linear_eq_lem_11262 {a b c : ℕ} (h : a = b) (h' : b = c) (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    mvpoly_poly_det_exists_lem_2 (M * N) = mvpoly_poly_det_exists_lem_2 M * mvpoly_poly_det_exists_lem_2 N := by subst h h'; simp only [matrix_linear_lt_lem_268, det_mul]
theorem det_eq_of_matrix_lem_58 {a b : ℕ} (e : b + 1 = a + 1) (x : Fin (a + 1) → ℂ) (P : Fin (a + 1) → Fin b → ℂ) (M : Matrix (Fin b) (Fin a) ℂ) :
    (of fun i => Fin.cons (x i) (P i ᵥ* M) : CoreArithmeticNs1920 (a + 1) ℂ).det =
      (of fun i => Fin.cons (x (Fin.cast e i)) (P (Fin.cast e i)) : CoreArithmeticNs1920 (b + 1) ℂ).det * mvpoly_poly_det_exists_lem_2 M := by
  obtain rfl := Nat.succ.inj e
  rw [matrix_linear_lt_lem_268, ← one_mul M.det, ← det_sum_mem_of_matrix_lem_6 1 0, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [core_arithmetic_eq_lem_17920, Matrix.mul_apply, Fin.sum_univ_succ]) fun p => by
    simp [core_arithmetic_eq_lem_17920, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct])
theorem matrix_linear_le_lem_4 {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℂ} {N : Matrix (Fin b) (Fin a) ℂ} (h : M * N = 1) : a ≤ b := by
  simpa [h] using (rank_mul_le_left M N).trans M.rank_le_width
variable {D D' E : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (c' : ComplexAnalyticNs30 D') (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem core_arithmetic_eq_lem_9512 (β : Matrix (Fin E.n) (Fin D'.n) ℚ) : mvpoly_poly_eq_lem_4 (β * α) y = mvpoly_poly_eq_lem_4 β (mvpoly_poly_eq_lem_4 α y) :=
  (congrArg (· *ᵥ y) (L.matrix_eq_lem_2850 β α)).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_ne_zero_lem_240 : mvpoly_poly_eq_lem_4 (D' := D) 1 y = y := (congrArg (· *ᵥ y) L.matrix_eq_lem_870).trans (one_mulVec y)
theorem coeff_eq_zero_lem_218 : D.Hom D 1 := ⟨by simp, fun _ h => (matrix_linear_ne_zero_lem_240 (D := D)).symm.subst (motive := (· ∈ D.X)) h⟩
def MatrixLinearNs1444 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Matrix (Fin c'.N) (Fin c.N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun v => c'.cd (mvpoly_poly_eq_lem_4 α (c.pt v))) (c.cd y)).toLinearMap
theorem matrix_eq_lem_2452 (c₁ : ComplexAnalyticNs30 D) {F : (Fin c.N → ℂ) →ₗ[ℂ] Fin c₁.N → ℂ} (e : ∀ v ∈ c.Ω, c₁.cd (c.pt v) = F v) (h : y ∈ D.X) :
    MatrixLinearNs1444 c c₁ 1 y = LinearMap.toMatrix' F := congrArg (fun A => LinearMap.toMatrix' A.toLinearMap) (F.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      ((c.op.1.eventually_mem (c.bij.2 y h).1).mono fun v m => (congrArg _ matrix_linear_ne_zero_lem_240).trans (e v m))).fderiv
theorem matrix_mem_lem_152 (h : y ∈ D.X) : MatrixLinearNs1444 c c 1 y = 1 := (matrix_eq_lem_2452 c c (F := .id) (fun v m => (c.bij.1 v m).2) h).trans LinearMap.toMatrix'_id
theorem core_arithmetic_eq_lem_18916 (c₁ : ComplexAnalyticNs30 D) (h : y ∈ D.X) : MatrixLinearNs1444 c c₁ 1 y = MatrixLinearNs1444 c c₁ 1 D.y₀ := by
  obtain ⟨⟨F, -, f⟩, G, g, -⟩ := And.intro (ComplexAnalyticNs6.MatrixLinearNs984.left c₁) (ComplexAnalyticNs6.MatrixLinearNs984.left c)
  obtain ⟨T, e⟩ : ∃ T : (Fin c.N → ℂ) →ₗ[ℂ] _, ∀ v ∈ c.Ω, c₁.cd (c.pt v) = T v := ⟨F ∘ₗ c.B.mulVecLin, fun v m =>
    (f _ (c.bij.1 v m).1).symm.trans (congrArg F (ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c m))⟩
  rw [matrix_eq_lem_2452 c c₁ e h, matrix_eq_lem_2452 c c₁ e mvpoly_poly_coeff_le_lem_62]
include hc ce
theorem cont_eq_of_matrix_lem_8 (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {G : Matrix (Fin c'.N) (Fin D'.n) ℂ}
    (e : G * (D'.pm (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v) * c'.B) = 1) : HasFDerivAt (fun v => c'.cd (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * ((submoduleMatrixMatrixDef_2 α).map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  have a1 : (submoduleMatrixMatrixDef_2 α).map ofReal * D.artinGaloisDef_152 (c.pt v) = D'.artinGaloisDef_152 (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v) * (submoduleMatrixMatrixDef_2 α).map ofReal := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_400, L.matrix_eq_lem_400]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (L.submodule_abs_mem_lem_16 a _)).trans (Matrix.map_mul (f := ofRealHom)))
  have a2 : (submoduleMatrixMatrixDef_2 α).map ofReal * D.pm (c.pt v) = D'.pm (submoduleMatrixMatrixDef_2 α *ᵥ c.pt v) * (submoduleMatrixMatrixDef_2 α).map ofReal := by
    simp only [PolynomialRingsNs280.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
  have m : ∀ x ∈ c.Ω, submoduleMatrixMatrixDef_2 α *ᵥ c.pt x ∈ D'.X := fun x hx => a.2 _ (c.bij.1 x hx).1
  generalize submoduleMatrixMatrixDef_2 α = g at *
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c'
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.restrictScalars ℝ) _).comp
      (ComplexAnalyticNs6.ComplexAnalyticNs144.tensor_liouville_eq_lem_346 hc ce mvpoly_poly_coeff_le_lem_62 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c'.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v)) v
    (c'.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c' hc ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w)
  rw [e2, log_sum_prod_exists_lem, L.matrix_linear_eq_of_matrix_lem_1158, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem ideal_discr_submodule_mem_lem_2 (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => c'.cd (mvpoly_poly_eq_lem_4 α (c.pt v))) v :=
  let ⟨_, e, _⟩ := matrix_linear_exists_lem c' hc ce (a.2 _ (c.bij.1 v h).1)
  (cont_eq_of_matrix_lem_8 c c' hc ce a h e).differentiableAt
theorem log_card_sum_le_lem (a : D.Hom D' α) (h : y ∈ D.X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : IsPolynomialRingsEqPred490 D'.n ℝ → F}
    (d : DifferentiableAt ℂ (fun v => f (c'.pt v)) (c'.cd (mvpoly_poly_eq_lem_4 α y))) : fderiv ℂ (fun v => f (mvpoly_poly_eq_lem_4 α (c.pt v))) (c.cd y) =
      (fderiv ℂ (fun v => f (c'.pt v)) (c'.cd (mvpoly_poly_eq_lem_4 α y))).comp (fderiv ℂ (fun v => c'.cd (mvpoly_poly_eq_lem_4 α (c.pt v))) (c.cd y)) := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  generalize c.cd y = v at m e
  subst e
  exact ((HasFDerivAt.comp v (f := fun v => c'.cd (mvpoly_poly_eq_lem_4 α (c.pt v))) d.hasFDerivAt (ideal_discr_submodule_mem_lem_2 c c' hc ce a m).hasFDerivAt).congr_of_eventuallyEq
    ((c.op.1.eventually_mem m).mono fun u k => congrArg f (c'.bij.2 _ (a.2 _ (c.bij.1 u k).1)).2.1.symm)).fderiv
theorem core_arithmetic_eq_of_matrix_lem_250 (c'' : ComplexAnalyticNs30 E) {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (a : D.Hom D' α) (b : D'.Hom E β) (h : y ∈ D.X) :
    MatrixLinearNs1444 c c'' (β * α) y = MatrixLinearNs1444 c' c'' β (mvpoly_poly_eq_lem_4 α y) * MatrixLinearNs1444 c c' α y := by
  simp only [MatrixLinearNs1444, core_arithmetic_eq_lem_9512]
  rw [log_card_sum_le_lem c c' hc ce a h (f := fun x => c''.cd (mvpoly_poly_eq_lem_4 β x)) (ideal_discr_submodule_mem_lem_2 c' c'' hc ce b (c'.bij.2 _ (a.2 y h)).1)]
  exact LinearMap.toMatrix'_comp _ _
include c c' in
theorem core_arithmetic_mem_lem_1058 (a : D.Hom D' α) {f : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ} (m : f ∈ D'.IsNormAbsExistsPred8) : (fun y => f (mvpoly_poly_eq_lem_4 α y)) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨o, C, k, b⟩ := m
  have mm := fun v (core_arithmetic_eq_lem_15176 : v ∈ c.Ω) => c'.bij.2 _ (a.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)
  obtain ⟨A, p, e⟩ := (submoduleMatrixMatrixDef_2 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(polynomial_rings_iff_lem_422 c).2 ((((polynomial_rings_iff_lem_422 c').1 o).comp (fun v m => (ideal_discr_submodule_mem_lem_2 c c' hc ce a m).differentiableWithinAt) fun v core_arithmetic_eq_lem_15176 => (mm v core_arithmetic_eq_lem_15176).1).congr
    fun v core_arithmetic_eq_lem_15176 => congrArg f (mm v core_arithmetic_eq_lem_15176).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b (mvpoly_poly_eq_lem_4 α y) (a.2 y hy)).trans ?_⟩
  have : ‖mvpoly_poly_eq_lem_4 α y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity) (abs_nonneg C)
theorem core_arithmetic_mem_lem_908 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (a : D.Hom D' α) (q p) : (fun y => MatrixLinearNs1444 c c' α y q p) ∈ CoreArithmeticNs3660 D := by
  obtain ⟨⟨H, h1, h2, -⟩, H', h_eq_hyp_8490, -, h3, -⟩ := And.intro (finrankDef_12 D c) (finrankDef_12 D' c')
  exact core_arithmetic_mem_lem_1202 ((h1 _).1 (h2 (fun v => c'.cd (mvpoly_poly_eq_lem_4 α (c.pt v)) q) ((h1 _).2
    (core_arithmetic_mem_lem_1202 (core_arithmetic_mem_lem_1058 c c' hc ce a ((h_eq_hyp_8490 _).1 (h3 q))) fun y h => by rw [(c.bij.2 y h).2.1])) (Pi.single p 1))) fun y h =>
      (DFunLike.congr_fun (fderiv_apply (ideal_discr_submodule_mem_lem_2 c c' hc ce a (c.bij.2 y h).1) q) _).symm
theorem det_mem_lem_22 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (a : D.Hom D' α) : (fun y => mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 c c' α y)) ∈ CoreArithmeticNs3660 D := by
  simp only [mvpoly_poly_det_exists_lem_2]
  split_ifs with e
  · simp only [det_apply']
    exact artin_galois_lt_of_sum_lem _ fun σ => (CoreArithmeticNs3660 D).smul_mem (x := fun y => ∏ i, MatrixLinearNs1444 c c' α y (Fin.cast e (σ i)) i)
      (Finset.prod_fn Finset.univ (fun i y => MatrixLinearNs1444 c c' α y (Fin.cast e (σ i)) i) ▸ prod_mem fun i _ => core_arithmetic_mem_lem_908 c c' hc ce finrankDef_12 a _ i) _
  exact zero_mem _
theorem core_arithmetic_eq_lem_16840 {g : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D g) (h : y ∈ D.X) : D.detDef_26 (coeff_deg_sum_mem_lem g) y * mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 c c g y) = 1 := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  obtain ⟨G, g1, g2⟩ := matrix_linear_exists_lem c hc ce (a.2.2.2 y h)
  rw [matrix_linear_lt_lem_268, show MatrixLinearNs1444 c c g y = G * ((submoduleMatrixMatrixDef_2 g).map ofReal * (D.pm (c.pt (c.cd y)) * c.B)) from (congrArg (fun A => LinearMap.toMatrix'
    A.toLinearMap) (cont_eq_of_matrix_lem_8 c c hc ce a.2.2 m (e.symm ▸ g1)).fderiv).trans (LinearMap.toMatrix'_toLin' _), e,
    show coeff_deg_sum_mem_lem g = (submoduleMatrixMatrixDef_2 g).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ArtinGaloisNs2080.P.matrix_linear_eq_lem_128 c hc ce (ArtinGaloisNs2080.P.mvpoly_poly_tot_deg_exists_lem_18 a) h ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) g2).trans ?_))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((congrArg (· * _) (matrix_eq_lem_1880 (ArtinGaloisNs2080.P.mvpoly_poly_tot_deg_exists_lem_18 a).1 y).symm).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _
    (Matrix.mulVec_injective (funext fun x => (mulVec_mulVec _ _ _).symm.trans (core_arithmetic_eq_lem_6354 h x))))))

theorem artin_galois_eq_lem_6736 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) : PolynomialRingsStruct412 := fun D D' d α ⟨_, a, β, b, e1, e2, _⟩ => by
  classical
  choose ch _ using matrix_linear_le_lem_368
  have i : ∀ {D D' : PolynomialRingsNs280} {α β}, D.Hom D' α → D'.Hom D β → β * α = 1 → ∀ (c : ComplexAnalyticNs30 D) (c' : ComplexAnalyticNs30 D'), ∀ y ∈ D.X,
      MatrixLinearNs1444 c' c β (mvpoly_poly_eq_lem_4 α y) * MatrixLinearNs1444 c c' α y = 1 := fun a b e c c' y h => by rw [← core_arithmetic_eq_of_matrix_lem_250 c c' hc ce c a b h, e, matrix_mem_lem_152 c h]
  have n : ∀ (c : ComplexAnalyticNs30 D) (c' : ComplexAnalyticNs30 D'), c.N = c'.N := fun c c' => (matrix_linear_le_lem_4 (i a b e1 c c' _ mvpoly_poly_coeff_le_lem_62)).antisymm (matrix_linear_le_lem_4 (i b a e2 c' c _ mvpoly_poly_coeff_le_lem_62))
  have u : ∀ (c : ComplexAnalyticNs30 D) (c' : ComplexAnalyticNs30 D'), ∀ y ∈ D.X, mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 c' c β (mvpoly_poly_eq_lem_4 α y)) * mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 c c' α y) = 1 := fun c c' y h => by
    rw [← matrix_linear_eq_lem_11262 (n c c') (n c c').symm, i a b e1 c c' y h, matrix_linear_lt_lem_268, det_one]
  have z := fun y h => right_ne_zero_of_mul_eq_one (u (ch D) (ch D') y h)
  refine ⟨fun y => if y ∈ D.X then (mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 (ch D) (ch D') α y))⁻¹ else 1, core_arithmetic_mem_lem_1202 (core_arithmetic_mem_lem_1058 (ch D) (ch D') hc ce a
    (det_mem_lem_22 _ _ hc ce finrankDef_12 b)) fun y h => (if_pos h).trans (eq_inv_of_mul_eq_one_left (u _ _ y h)).symm, core_arithmetic_mem_lem_1202
      (det_mem_lem_22 _ _ hc ce finrankDef_12 a) fun y h => (congrArg _ (if_pos h)).trans (inv_inv _), fun y h => (if_pos h).trans_ne
        (inv_ne_zero (z y h)), ?_, fun f => core_arithmetic_mem_lem_1058 (ch D) (ch D') hc ce a, fun g g' p p' e y h => ?_, fun c c' => ?_⟩
  · rintro rfl rfl
    exact funext fun y => ite_eq_right_iff.2 fun h => by rw [matrix_mem_lem_152 _ h, matrix_linear_lt_lem_268, det_one, inv_one]
  · have := (core_arithmetic_eq_of_matrix_lem_250 _ (ch D) hc ce (ch D') p.2.2 a h).symm.trans (e ▸ core_arithmetic_eq_of_matrix_lem_250 (ch D) (ch D') hc ce (ch D') a p'.2.2 h)
    replace this := (matrix_linear_eq_lem_11262 (n _ _).symm rfl _ _).symm.trans ((congrArg mvpoly_poly_det_exists_lem_2 this).trans (matrix_linear_eq_lem_11262 rfl (n _ _).symm _ _))
    beta_reduce
    rw [if_pos h, if_pos (show mvpoly_poly_eq_lem_4 g y ∈ D.X from p.2.2.2 y h), eq_inv_of_mul_eq_one_left (core_arithmetic_eq_lem_16840 (ch D) hc ce p h),
      eq_inv_of_mul_eq_one_left (core_arithmetic_eq_lem_16840 (y := mvpoly_poly_eq_lem_4 α y) (ch D') hc ce p' (a.2 y h)), ← mul_inv, ← mul_inv, this]
  have k : ∀ y ∈ D.X, mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 c c' α y) = mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 (ch D') c' 1 D'.y₀) * mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 c (ch D) 1 D.y₀) * mvpoly_poly_det_exists_lem_2 (MatrixLinearNs1444 (ch D) (ch D') α y) := fun y h => by
    have := core_arithmetic_eq_of_matrix_lem_250 c (ch D) hc ce (ch D') coeff_eq_zero_lem_218 a h
    rw [Matrix.mul_one, matrix_linear_ne_zero_lem_240, core_arithmetic_eq_lem_18916 c _ h] at this
    rw [mul_right_comm, mul_assoc, ← matrix_linear_eq_lem_11262 (n _ _).symm ((n _ c').trans (n c c').symm), ← this, ← core_arithmetic_eq_lem_18916 _ c' (a.2 y h),
      ← matrix_linear_eq_lem_11262 ((n c c').symm.trans (n c _)) (n c _).symm]
    exact congrArg mvpoly_poly_det_exists_lem_2 ((congrArg (MatrixLinearNs1444 c c' · y) α.one_mul.symm).trans (core_arithmetic_eq_of_matrix_lem_250 c _ hc ce c' a coeff_eq_zero_lem_218 h))
  refine ⟨congrArg (· + 1) (n c c').symm, _, left_ne_zero_of_mul ((k _ mvpoly_poly_coeff_le_lem_62).symm.trans_ne (right_ne_zero_of_mul_eq_one
    (u c c' _ mvpoly_poly_coeff_le_lem_62))), fun f m y h => ?_⟩
  beta_reduce
  rw [if_pos h, mul_inv_eq_iff_eq_mul₀ (z y h), mul_right_comm, ← k y h, mul_comm]
  refine .trans (congrArg det (congrArg of (funext fun i => congrArg _ (funext fun p => ?_)))) (det_eq_of_matrix_lem_58 _ (fun i => f i (mvpoly_poly_eq_lem_4 α y))
    (fun i p => fderiv ℂ (fun v => f i (c'.pt v)) (c'.cd (mvpoly_poly_eq_lem_4 α y)) (Pi.single p 1)) _)
  rw [log_card_sum_le_lem c c' hc ce a h (((polynomial_rings_iff_lem_422 c').1 (m i).1).differentiableAt (c'.op.1.mem_nhds (c'.bij.2 _ (a.2 y h)).1)),
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (mul_comm _ _)

end PureShimura.MatrixLinearNs14.G
