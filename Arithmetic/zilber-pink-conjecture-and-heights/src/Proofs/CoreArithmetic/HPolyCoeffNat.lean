import Proofs.CoreArithmetic.HCoreArithmeticLePart2
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.H
open Matrix Complex Filter Topology MatrixLinearNs642.B PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 PureShimura.ComplexAnalyticNs6.MatrixLinearNs984 PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
open CombinatoricsGraphNs1064 (MatrixLinearNs2538 IsAnalyticCompactExpExistsPred)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476 matrix_linear_eq_lem_2506 core_arithmetic_mem_lem_822)
open CombinatoricsGraphNs1064.Y (IsCombinatoricsGraphExistsPred combinatorics_graph_eq_lem_30 polynomial_rings_eq_lem_5700 card_exists_lem_116 core_arithmetic_eq_lem_9512 exp_norm_ne_zero_lem_2)
open MatrixLinearNs2372 (ex)
open scoped N.CoreArithmeticNs3758
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℂ} {M k : ℕ}

theorem IsPolyCoeffNatDegNeZeroPred : Lie.IsFinrankClosedConvexExistsPred := L.matrix_linear_eq_lem_10916
theorem combinatoricsGraphDef_12 : Lie.CoreArithmeticNs1244 := L.submodule_eq_lem_448
theorem coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred := CombinatoricsGraphNs1064.Y.coreArithmeticDef_1672 complex_analytic_eq_lem_4 artinGaloisDef_260 IsNormAbsLtPred combinatoricsGraphDef_36
theorem cont_has_deriv_eventually_lem (A : CoreArithmeticNs1920 D.n ℂ) {Y : ℝ → IsPolynomialRingsEqPred490 D.n ℂ} {Y' : IsPolynomialRingsEqPred490 D.n ℂ} (h : HasDerivAt Y Y' 0) : HasDerivAt (fun t => A *ᵥ Y t) (A *ᵥ Y') 0 :=
  ((LinearMap.toContinuousLinearMap A.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
theorem core_arithmetic_eq_zero_of_has_deriv_lem_2 {Y W : ℝ → IsPolynomialRingsEqPred490 D.n ℂ} {Y' W' u : IsPolynomialRingsEqPred490 D.n ℂ} (a : HasDerivAt Y Y' 0) (b : HasDerivAt W W' 0) (hy : y ∈ D.X) (z : Y 0 = mvpoly_poly_eq_lem_10 y)
    (r : ∀ᶠ t in 𝓝 0, ad D.L ℂ (Y t) *ᵥ W t = I • W t) (e : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ u = I • u) : matrixLinearDef_2 D u W' = 0 := by
  have d : HasDerivAt (fun t => ad D.L ℂ (Y t) *ᵥ W t) (ad D.L ℂ (Y 0) *ᵥ W' + ad D.L ℂ Y' *ᵥ W 0) 0 := by
    simp only [ad, sum_mulVec, smul_mulVec, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 a i).fun_smul (cont_has_deriv_eventually_lem _ b)
  have k := congrArg (matrixLinearDef_2 D u) (d.unique ((b.fun_const_smul I).congr_of_eventuallyEq r))
  have abelianHeightsDef_526 := r.self_of_nhds
  rw [z] at abelianHeightsDef_526 k
  have z' : ad D.L ℂ (W 0) *ᵥ u = 0 := polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 hy)) (shift abelianHeightsDef_526) e
  rw [matrix_eq_lem_1910 Y'] at k
  simp only [map_add, map_neg, map_smul, complex_analytic_eq_lem_522, z', e, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at k
  linear_combination (I / 2) * k + matrixLinearDef_2 D u W' * I_mul_I
theorem det_eq_zero_lem_12 {N : ℕ} {x : Fin (N + 1) → ℂ} {l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {n : Fin N → ℂ} {μ : ℂ} (z : n ≠ 0)
    (h : ∀ i, l i n = x i * μ) : (deriv_dvd_lem x l).det = 0 :=
  exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-μ) n, fun e => z (funext fun p => congrFun e p.succ), funext fun i => by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change x i * -μ + ∑ p, l i (Pi.single p 1) * n p = 0
    rw [mul_neg, ← h, neg_add_eq_zero]
    conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)⟩

variable (c : ComplexAnalyticNs30 D)
def IsMatrixLinearExistsPred280 (f : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ :=
  (deriv_dvd_lem (fun i => f i y) fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y)).det
theorem diff_matrix_det_eventually_lem {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : D.ComplexAnalyticNs154 f) {v : Fin c.N → ℂ} (m : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => f (c.pt v)) v :=
  ((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c).1 h).differentiableAt (c.op.1.mem_nhds m)
section
variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω) (a : MatrixLinearNs34 D g) {φ : (Fin c.N → ℂ) → Fin c.N → ℂ} (d : DifferentiableAt ℂ φ v)
  (t : ∀ᶠ x in 𝓝 v, φ x ∈ c.Ω ∧ IsTensorLiouvilleMemPred2 D g (c.pt x) (c.pt (φ x)))
include h a d t
theorem matrix_det_deriv_eq_lem_16 : D.detDef_26 g (c.pt v) * (LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap).det = 1 := by
  obtain ⟨m1, t0⟩ := t.self_of_nhds
  generalize hA : LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap = A
  have e2 : ∀ u w, D.artinGaloisDef_152 (c.pt (φ v)) *ᵥ u = I • u →
      matrixLinearDef_2 D u (mvpoly_poly_eq_lem_10 (fderiv ℝ c.pt (φ v) (A *ᵥ w))) = matrixLinearDef_2 D u (g *ᵥ mvpoly_poly_eq_lem_10 (fderiv ℝ c.pt v w)) := fun u w e => by
    have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have x : HasDerivAt (fun t : ℝ => mvpoly_poly_eq_lem_10 (c.pt (v + t • w))) (mvpoly_poly_eq_lem_10 (fderiv ℝ c.pt v w)) 0 :=
      (LinearMap.toContinuousLinearMap (matrixLinearDef_406 D.n)).hasFDerivAt.comp_hasDerivAt 0
        ((c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
    have y : HasDerivAt (fun t : ℝ => mvpoly_poly_eq_lem_10 (c.pt (φ (v + t • w)))) (mvpoly_poly_eq_lem_10 (fderiv ℝ c.pt (φ v) (A *ᵥ w))) 0 := by
      rw [← hA, LinearMap.toMatrix'_mulVec]
      exact (LinearMap.toContinuousLinearMap (matrixLinearDef_406 D.n)).hasFDerivAt.comp_hasDerivAt 0
        (((c.matrix_linear_eq_lem_6810.1 _ m1).differentiableAt.hasFDerivAt.comp v (d.hasFDerivAt.restrictScalars ℝ)).comp_hasDerivAt_of_eq 0 l (by simp))
    rw [← sub_eq_zero, ← map_sub]
    refine core_arithmetic_eq_zero_of_has_deriv_lem_2 y (y.fun_sub (cont_has_deriv_eventually_lem g x)) t0.1 (by simp) (((show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by
      simpa using l.continuousAt.tendsto).eventually t).mono fun s q => ?_) e
    have := core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 q.2.1) (mvpoly_poly_eq_lem_10 (c.pt (φ (v + s • w))) - g *ᵥ mvpoly_poly_eq_lem_10 (c.pt (v + s • w)))
    rwa [q.2.2] at this
  have matrix_linear_eq_lem_9940 : ∀ η w, D.artinGaloisDef_152 D.y₀ *ᵥ η = I • η →
      matrixLinearDef_2 D (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = matrixLinearDef_2 D η (c.B *ᵥ w) := fun η w e => by
    have f := matrixDef_10 c IsPolyCoeffNatDegNeZeroPred combinatoricsGraphDef_12 h e
    have f1 := congrArg (· *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_120 (c.bij.1 v h).1 a t0).a
    simp only [← mulVec_mulVec, matrix_linear_mem_lem_1780 f] at f1
    have f2 := core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 t0.1) (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η)
    rw [f1] at f2
    have p := mvpoly_poly_eq_lem_28 c IsPolyCoeffNatDegNeZeroPred combinatoricsGraphDef_12 m1 f2 (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) artinGaloisDef_232
      (convexMeasureDef_696 D.mem) (shift (matrix_linear_eq_zero_lem_130 c v)) (matrix_linear_eq_zero_lem_130 c w)
    have z' : ∀ x, matrixLinearDef_2 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_analytic_eq_lem_522, z, map_zero]
    rw [e2 _ _ f2, complex_analytic_eq_lem_162, core_arithmetic_mem_lem_822 a, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((mvpoly_poly_eq_lem_28 c IsPolyCoeffNatDegNeZeroPred combinatoricsGraphDef_12 h f w).symm.trans p)]
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * R = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := submodule_abs_le_of_matrix_lem c IsPolyCoeffNatDegNeZeroPred combinatoricsGraphDef_12 x
    rw [hR, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : R * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hR, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * R)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (c.B *ᵥ v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ *
      (1 + c.B * ((A - 1) * R)) = matrix_linear_mem_lem_2370 D.L ℂ := mvpoly_poly_coeff_eq_lem_76 fun u x => by
    have b : ∀ s w, matrixLinearDef_2 D (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ s) (c.B *ᵥ w) = matrixLinearDef_2 D s (c.B *ᵥ w) := fun s w => by
      rw [← complex_analytic_eq_lem_216, core_arithmetic_eq_lem_17600 (matrix_linear_eq_zero_lem_130 c w)]
    have a := matrix_linear_eq_lem_9940 _ (R *ᵥ x) (core_arithmetic_eq_lem_9828 D.mem u)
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
theorem det_eq_lem_230 {f : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : ∀ i, D.ComplexAnalyticNs154 (f i)) {H : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ}
    {l : Fin (c.N + 1) → (Fin c.N → ℂ) →L[ℂ] ℂ} (b : ∀ i, HasFDerivAt (H i) (l i) v)
    (e : ∀ i, ∀ᶠ x in 𝓝 v, f i (c.pt (φ x)) = D.detDef_26 g (c.pt x) ^ k * H i x) :
    IsMatrixLinearExistsPred280 c f (c.pt (φ v)) = D.detDef_26 g (c.pt v) ^ ((c.N + 1) * k + 1) * (deriv_dvd_lem (fun i => H i v) l).det := by
  have m := t.self_of_nhds.1
  have q := matrix_det_eq_lem_94 (x := fun i => H i v) (x' := fun i => f i (c.pt (φ v))) (l := l)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (φ v)) (μ := fderiv ℂ (fun v => D.detDef_26 g (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap) (fun i => (e i).self_of_nhds) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) v (diff_matrix_det_eventually_lem c (hf i) m).hasFDerivAt d.hasFDerivAt).unique
        ((((diff_matrix_det_eventually_lem c (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem combinatoricsGraphDef_36 g).1 h).fun_pow k).hasFDerivAt.mul (b i)).congr_of_eventuallyEq (e i)))
  rw [IsMatrixLinearExistsPred280, (c.bij.1 _ m).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc, ← q, mul_left_comm, matrix_det_deriv_eq_lem_16 c h a d t, mul_one]
end
theorem cont_has_deriv_mem_of_compact_lem (a : D.MatrixLinearNs1498) (j : Fin a.m) : ∃ φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
    AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ IsTensorLiouvilleMemPred2 D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p)) := by
  obtain ⟨F, -, hF⟩ := left c
  have a0 : ∀ v, MatrixLinearNs34 D (D.e2 (c.B *ᵥ v)) := fun v => (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ matrix_linear_mem_lem_1022).2.1 _ (core_arithmetic_eq_lem_17600 (matrix_linear_eq_zero_lem_130 c v)))
  refine ⟨fun p => F (D.co D.y₀ (IsCombinatoricsGraphExistsPred D.y₀ (G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)))), fun p z m => ?_⟩
  obtain ⟨y, t⟩ := injDef_122 (c.bij.1 _ m).1 (a := a) (core_arithmetic_le_lem_5316 j) p.1 z
  have t' := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 matrix_linear_mem_lem_1022 (a0 p.2) (matrix_linear_eq_lem_13114 c m ▸ (((complex_analytic_eq_lem_4 D).1 _ matrix_linear_mem_lem_1022).2 _ (c.bij.1 _ m).1).2.1) (matrix_linear_prop_lem_1686 _ _ _)).1 t
  refine ⟨((LinearMap.toContinuousLinearMap F).analyticAt _).comp (polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred matrix_linear_mem_lem_1022
    (G := fun p : ℂ × (Fin c.N → ℂ) => G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)) (PolynomialRingsRingNs.mul
      (fun i l => AnalyticAt.comp (g := fun ζ => G a (Pi.single j 1) ζ i l) (discr_eq_zero_lem _ _ _ i l) analyticAt_fst)
      (MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp analyticAt_snd))))
    (fun q => matrix_linear_eq_lem_2506 (matrix_linear_prop_lem_1686 _ _ _) (a0 _)) t').2.2, ?_⟩
  beta_reduce
  rw [card_exists_lem_116 artinGaloisDef_260 matrix_linear_mem_lem_1022 (matrix_linear_eq_lem_2506 (matrix_linear_prop_lem_1686 _ _ _) (a0 _)) t', hF y t.1, (c.bij.2 y t.1).2.1]
  exact ⟨(c.bij.2 y t.1).1, t⟩
theorem has_deriv_exists_lem_4 {a : D.MatrixLinearNs1498} {j : Fin a.m} {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ}
    (hφ : ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
      AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ IsTensorLiouvilleMemPred2 D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p))) :
    φ (0, v) = v ∧ ∃ n, n ≠ 0 ∧ HasDerivAt (fun ζ : ℂ => φ (ζ, v)) n 0 := by
  have hx := (c.bij.1 v h).1
  have r : ∀ u : ℝ, c.pt (φ (u, v)) = prod_eq_lem_152 (u • card_iff_lem_18 (a.N j)) *ᵥ c.pt v := fun u => by
    rw [← combinatorics_graph_eq_lem_728, ← card_exists_lem_116 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 _ _ _) (combinatorics_graph_eq_lem_168 a _ hx u), card_exists_lem_116 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 _ _ _) (hφ (u, v) le_rfl h).2.2]
  have abelianHeightsDef_526 : φ (0, v) = v := by
    rw [← (c.bij.1 _ (hφ (0, v) le_rfl h).2.1).2, show c.pt (φ (0, v)) = _ from r 0, combinatorics_graph_eq_lem_1368]
    simp [(c.bij.1 v h).2]
  have n := ((hφ (0, v) le_rfl h).1.comp (f := fun ζ : ℂ => (ζ, v)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  generalize deriv (φ ∘ fun ζ : ℂ => (ζ, v)) 0 = n' at n
  refine ⟨abelianHeightsDef_526, n', fun e => combinatorics_graph_ne_zero_lem_276 a hx j ?_, n⟩
  have n1 : HasDerivAt (fun u : ℝ => φ (u, v)) n' 0 := hasDerivAt_pi.2 fun l => (hasDerivAt_pi.1 n l).comp_ofReal (z := 0)
  have b := (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 n1 abelianHeightsDef_526.symm
  rw [e, map_zero] at b
  simp only [Function.comp_def, r, combinatorics_graph_eq_lem_1368, smul_lie, lie_smul] at b
  simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_smul
    ((hasDerivAt_id' (0 : ℝ)).smul_const _)).fun_const_smul _)).unique b
omit c in
theorem det_tendsto_deriv_eq_lem {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Θ : Fin (N + 1) → E → ℂ} {p : ℝ → E} {p₀ : E}
    (A : (Fin N → ℂ) →L[ℂ] E) (a : ∀ i, AnalyticAt ℂ (Θ i) p₀) (l : Tendsto p atTop (𝓝 p₀))
    (z : (deriv_dvd_lem (fun i => Θ i p₀) fun i => (fderiv ℂ (Θ i) p₀).comp A).det = 0) :
    Tendsto (fun t => (deriv_dvd_lem (fun i => Θ i (p t)) fun i => (fderiv ℂ (Θ i) (p t)).comp A).det) atTop (𝓝 0) := by
  rw [← z]
  exact (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => Fin.cases
    ((a i).continuousAt.tendsto.comp l) (fun s => ((a i).fderiv.continuousAt.clm_apply
      (continuousAt_const (y := A (Pi.single s 1)))).tendsto.comp l) s)

set_option maxHeartbeats 800000 in
theorem matrix_linear_eq_lem_2250 (M0 : 0 < M) {f : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : ∀ i, D.ArtinGaloisNs1316 M k (f i)) : MatrixLinearNs2538 D ((c.N + 1) * k + 1) (IsMatrixLinearExistsPred280 c f) := by
  intro a x hx j y hy
  obtain ⟨η, val_fld_3528, O, h_step_hyp_61580, o', -, H⟩ := coreArithmeticDef_1672 D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  choose Θ a1 a2 _ using fun i => H k (f i) (hf i)
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx).1, (c.bij.2 x hx).2.1⟩
  obtain ⟨φ, hφ⟩ := cont_has_deriv_mem_of_compact_lem c a j
  obtain ⟨B, hB⟩ : ∃ B : (Fin c.N → ℂ) →L[ℂ] IsPolynomialRingsEqPred490 D.n ℂ, ∀ x, B x = c.B *ᵥ x := ⟨LinearMap.toContinuousLinearMap c.B.mulVecLin, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ → Fin a.m → ℂ, ∀ ζ, q ζ = fun l => ex (Pi.single (M := fun _ => ℂ) j ζ l / (2 * M)) := ⟨_, fun _ => rfl⟩
  obtain ⟨q₀, h0⟩ : ∃ q₀ : Fin a.m → ℂ, ∀ l, q₀ l = if l = j then 0 else 1 := ⟨_, fun _ => rfl⟩
  have wittSubspaceDef_448 : B v ∈ O := o' ⟨_, rfl, (matrix_linear_eq_lem_13114 c h).trans (hB v).symm⟩
  have h_step_hyp_54008 : ∀ᶠ x in 𝓝 v, x ∈ c.Ω ∧ B x ∈ O := (c.op.1.eventually_mem h).and ((B.continuous.tendsto v).eventually (h_step_hyp_61580.eventually_mem wittSubspaceDef_448))
  have sum_eq_lem_636 : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ l, -η < (Pi.single (M := fun _ => ℂ) j ζ l).im := fun ζ z l => by
    by_cases e : l = j
    · rw [e, Pi.single_eq_same]; linarith
    · simp [e, val_fld_3528]
  replace a2 : ∀ i x, x ∈ c.Ω ∧ B x ∈ O → ∀ ζ y, 0 ≤ ζ.im → IsTensorLiouvilleMemPred2 D (G a (Pi.single j 1) ζ) (c.pt x) y →
      f i y = D.detDef_26 (G a (Pi.single j 1) ζ) (c.pt x) ^ k * Θ i (q ζ, B x) := fun i x m ζ y z t => by
    rw [matrix_linear_mem_lem_1858] at t ⊢
    rw [← a2 i _ (c.bij.1 x m.1).1 (by rw [matrix_linear_eq_lem_13114 c m.1, ← hB]; exact m.2) _ y (sum_eq_lem_636 ζ z) t, matrix_linear_eq_lem_13114 c m.1, hq, hB, mul_comm]
  have m0 : q₀ ∈ Metric.ball 0 (Real.exp (Real.pi * η / M)) := Metric.closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by rw [h0]; split_ifs <;> simp))
  have lq : ∀ u : ℝ, Tendsto (fun t : ℝ => q (I * t + u)) atTop (𝓝 q₀) := fun u => tendsto_pi_nhds.2 fun l => by
    simp only [hq, h0]
    split_ifs with e
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [exp_norm_ne_zero_lem_2 M0, e, Pi.single_eq_same, add_im, I_mul_im, ofReal_re, ofReal_im, add_zero]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    · simp [e, ex]
  have convexMeasureDef_642 := lq 0
  simp only [ofReal_zero, add_zero] at convexMeasureDef_642
  have it : ∀ t : ℝ, 0 ≤ t → 0 ≤ (I * t).im := fun t h => by simpa using h
  have fd : ∀ i, ∀ r ∈ Metric.ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)), HasFDerivAt (fun x => Θ i (r, B x))
      ((fderiv ℂ (Θ i) (r, B v)).comp ((0 : _ →L[ℂ] _).prod B)) v := fun i r m =>
    HasFDerivAt.comp (g := Θ i) v (a1 i _ ⟨m, wittSubspaceDef_448⟩).differentiableAt.hasFDerivAt ((hasFDerivAt_const r v).prodMk B.hasFDerivAt)
  have z : (deriv_dvd_lem (fun i => Θ i (q₀, B v)) fun i => (fderiv ℂ (Θ i) (q₀, B v)).comp ((0 : _ →L[ℂ] _).prod B)).det = 0 := by
    obtain ⟨abelianHeightsDef_526, n', n0, n⟩ := has_deriv_exists_lem_4 c h hφ
    have μ := ((poly_nat_deg_exists_lem_2 a (Pi.single j 1) 1 (c.pt v) 0).differentiableAt.fun_pow k).hasDerivAt
    have n1 := n.continuousAt.tendsto.comp (continuous_ofReal.tendsto 0)
    rw [abelianHeightsDef_526] at n1
    refine det_eq_zero_lem_12 n0 fun i => ((((fd i _ m0).comp_hasDerivAt_of_eq 0 n abelianHeightsDef_526.symm).comp_ofReal
      (z := 0)).unique (((μ.const_mul _).comp_ofReal (z := 0)).congr_of_eventuallyEq ((n1.eventually h_step_hyp_54008).mono fun u m => ?_)))
    replace m : φ (u, v) ∈ c.Ω ∧ B (φ (u, v)) ∈ O := m
    refine tendsto_nhds_unique_of_eventuallyEq ((a1 i (q₀, B (φ (u, v))) ⟨m0, m.2⟩).continuousAt.tendsto.comp
      (convexMeasureDef_642.prodMk_nhds tendsto_const_nhds)) (((a1 i (q₀, B v) ⟨m0, wittSubspaceDef_448⟩).continuousAt.tendsto.comp
        ((lq u).prodMk_nhds tendsto_const_nhds)).mul_const _) ((eventually_ge_atTop 0).mono fun t t0 => ?_)
    have t1 := (hφ (u, v) le_rfl h).2.2
    have t2 := (hφ (I * t, _) (it t t0) m.1).2.2
    have matrix_linear_le_lem_2088 := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 _ _ _) t1 (matrix_linear_prop_lem_1686 _ _ _)).1 t2
    rw [← convex_measure_eq_lem_5582] at matrix_linear_le_lem_2088
    have e := (a2 i _ m _ _ (it t t0) t2).symm.trans (a2 i v ⟨h, wittSubspaceDef_448⟩ _ _ (by simpa using t0) matrix_linear_le_lem_2088)
    rw [convex_measure_eq_lem_5582, card_prod_mem_lem_62 hx t1, mul_pow, mul_assoc] at e
    simpa only [one_mul, mul_comm, Function.comp] using mul_left_cancel₀ (pow_ne_zero _ (artin_galois_ne_zero_lem_398 t1.1 t2)) e
  refine (det_tendsto_deriv_eq_lem _ (fun i => a1 i _ ⟨m0, wittSubspaceDef_448⟩) (convexMeasureDef_642.prodMk_nhds tendsto_const_nhds) z).congr' ((eventually_ge_atTop 0).mono fun t t0 => ?_)
  have t1 := hφ (I * t, v) (it t t0) h
  have w := det_eq_lem_230 c h (matrix_linear_prop_lem_1686 a (Pi.single j 1) (I * t)) (φ := fun x => φ (I * t, x)) (k := k)
    (t1.1.comp (f := fun x => (I * t, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    (h_step_hyp_54008.mono fun x m => (hφ (I * t, x) (it t t0) m.1).2) (fun i => (hf i).1.1) (fun i => fd i _ (hq _ ▸ CombinatoricsGraphNs1064.Y.polynomial_rings_le_lem_380 M0 (sum_eq_lem_636 _ (it t t0))))
    fun i => h_step_hyp_54008.mono fun x m => a2 i x m _ _ (it t t0) (hφ (I * t, x) (it t t0) m.1).2.2
  beta_reduce
  rw [← card_exists_lem_116 artinGaloisDef_260 hx (CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) (hy t t0), ← matrix_linear_mem_lem_1858, card_exists_lem_116 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 _ _ _) t1.2.2, w,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (artin_galois_ne_zero_lem_398 hx t1.2.2))]

end PureShimura.CoreArithmeticNs3740.H
