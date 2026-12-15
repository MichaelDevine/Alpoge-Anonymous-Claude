import Proofs.CoreArithmetic.HPolyCoeffNat
import Proofs.MatrixLinear.HMatrixEq1370
import Proofs.CoreArithmetic.CoreArithmeticNs1726CoreArithmeticEq
import Proofs.CoreArithmetic.FinitelyGeneratedOfDegreTendstoNormEventually

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.H
open Matrix Complex Filter Topology
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730 AbelianHeightsNs314 MatrixLinearNs2538)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476)
open CombinatoricsGraphNs1064.Y (IsCombinatoricsGraphExistsPred combinatorics_graph_eq_lem_30 polynomial_rings_eq_lem_5700 card_exists_lem_116 core_arithmetic_eq_lem_9512 combinatorics_graph_eq_zero_lem_30 norm_eq_lem_106 core_arithmetic_eq_lem_1408 combinatorics_graph_mem_lem_288 combinatorics_graph_eq_lem_2154 combinatorics_graph_eq_lem_4870 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (schemesCurvesDef_654 core_arithmetic_mem_lem_812 mvpoly_poly_coeff_le_lem_62)
open U
open scoped N.CoreArithmeticNs3758
open Metric
open CombinatoricsGraphNs1064 (AbelianHeightsNs112)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 polynomial_rings_mem_lem_578)
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
open W (matrix_eq_lem_36 deriv_eq_zero_lem)
variable {D : PolynomialRingsNs280} {M k w : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem computable_exists_lem_16 {δ : ℝ} (h : 0 < δ) (m : ℕ) : ∃ C, ∀ σ : ℝ, 0 ≤ σ → Real.exp (-(δ * σ)) * (1 + σ) ^ m ≤ C :=
  ⟨m.factorial * Real.exp δ / δ ^ m, fun σ z => by
    have := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (δ * (1 + σ)) (by positivity) m)
    rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_left_comm,
      ← Real.exp_add, mul_comm (1 + σ), show δ * σ + δ = δ * (1 + σ) by ring]
    exact this⟩
theorem norm_le_lem_518 (M0 : 0 < M) (h : D.ArtinGaloisNs1316 M k f) (u : MatrixLinearNs2538 D k f) (a : D.MatrixLinearNs1498) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, val_fld_3528, O, h_step_hyp_61580, o', -, H⟩ := coreArithmeticDef_1672 D M a a.K M0 a.matrix_linear_exists_lem_198.1 a.matrix_linear_exists_lem_198.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  obtain ⟨witt_fld, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := CombinatoricsGraphNs1064.Y.analytic_prod_exists_lem (isOpen_ball.prod h_step_hyp_61580) a1 (fun p m j e => a3 u p m ⟨j, e⟩) Finset.univ
  have δ0 : 0 < Real.pi / M := by positivity
  have artin_galois_le_lem_2234 := Set.prod_mono (closedBall_subset_ball (x := (0 : Fin a.m → ℂ))
    (Real.one_lt_exp_iff.2 (show 0 < Real.pi * η / M by positivity))) o'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.matrix_linear_exists_lem_198.1.image_of_continuousOn (((complex_analytic_eq_lem_4 D).1 _ mvpoly_poly_coeff_le_lem_62).1.mono a.matrix_linear_exists_lem_198.2))
    ).exists_bound_of_continuousOn (mvpoly_poly_eq_lem_1986.continuousOn.mono artin_galois_le_lem_2234)
  obtain ⟨B, b, constantZero, hB⟩ := CombinatoricsGraphNs1064.Y.norm_exists_lem_68 a combinatoricsGraphDef_36
  obtain ⟨E, hE⟩ := computable_exists_lem_16 δ0 (b * k)
  refine ⟨|C| * B ^ k * E, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have q : ∀ j, ‖MatrixLinearNs2372.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi / M * t j)) := fun j => by rw [CombinatoricsGraphNs1064.Y.exp_norm_ne_zero_lem_2 M0, I_mul_im, ofReal_re]
  have m : ((fun j => MatrixLinearNs2372.ex (I * t j / (2 * M))), D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (q j).trans_le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg δ0.le (t0 j))))), x, hx, rfl⟩
  have s0 : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun j _ => t0 j
  have n : ‖fun j => I * t j‖ ≤ ∑ j, t j := (pi_norm_le_iff_of_nonneg s0).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (t0 j)]
    exact Finset.single_le_sum (fun j _ => t0 j) (Finset.mem_univ j)
  have polynomial_rings_not_lem_24 := (hB _ x (a.matrix_linear_exists_lem_198.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right n 1) b) constantZero)
  rw [← a2 x (a.matrix_linear_exists_lem_198.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => by rw [I_mul_im, ofReal_re]; linarith [t0 j]) tr, polynomial_rings_eq_lem_4406 _ (artin_galois_le_lem_2234 m), norm_mul,
    norm_mul, norm_pow, norm_prod]
  simp only [q]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ((hC _ m).trans (le_abs_self C)) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) polynomial_rings_not_lem_24 k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (hE _ s0) (by positivity)))
  rw [mul_pow, ← pow_mul]
  ring
theorem core_arithmetic_eq_lem_14290 (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (M0 : 0 < M) (d : 3 ∣ M) (h : D.ArtinGaloisNs1316 M k f) (u : MatrixLinearNs2538 D k f) : AbelianHeightsNs314 D k f := by
  obtain ⟨𝒞, f1, f2, -⟩ := IsNormLePred22 D M M0 d
  choose C hC using norm_le_lem_518 M0 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C' ^ 2, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← finrank_abs_zmod_eq_lem, ← matrix_linear_exists_lem_786 h i m]
  exact pow_le_pow_left₀ sqrt_norm_le_lem_8 ((abs_le_lem_2132 (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 i) m)).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))) 2
theorem deriv_eq_lem_210 (c : ComplexAnalyticNs30 D) (h : D.ComplexAnalyticNs154 f) (hy : y ∈ D.X) (v : Fin c.N → ℂ) :
    matrix_eq_lem_36 D (c.B *ᵥ v) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) v := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (diff_matrix_det_eventually_lem c h m).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • v) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
theorem core_arithmetic_prop_of_det_lem_8 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (c : ComplexAnalyticNs30 D) (M0 : 0 < M) (d : 3 ∣ M) {N : ℕ} (e : N = c.N) {β : Fin N → IsPolynomialRingsEqPred490 D.n ℂ}
    (hβ : ∀ i, D.pm D.y₀ *ᵥ β i = β i) {s : Fin (N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, D.ArtinGaloisNs1316 M k (s i))
    (hg : ∀ y, g y = (of fun j => (Fin.cons (s j y) fun i => matrix_eq_lem_36 D (β i) (s j) y : Fin (N + 1) → ℂ)).det) :
    D.ArtinGaloisNs1316 M (k * (N + 1) + 1) g ∧ AbelianHeightsNs314 D (k * (N + 1) + 1) g := by
  subst e
  choose v core_arithmetic_eq_lem_15176 using fun i => ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c IsPolyCoeffNatDegNeZeroPred combinatoricsGraphDef_12 (β i)
  have F : D.ArtinGaloisNs1316 M ((c.N + 1) * k + 1) (IsMatrixLinearExistsPred280 c s) := ComplexAnalyticNs6.ComplexAnalyticNs104.polynomial_rings_eq_lem_2490 IsPolyCoeffNatDegNeZeroPred combinatoricsGraphDef_12 finrankDef_12 D c M k s h
  obtain ⟨C, b⟩ := core_arithmetic_eq_lem_14290 IsNormLePred22 M0 d F (matrix_linear_eq_lem_2250 c M0 h)
  have e : ∀ y ∈ D.X, g y = IsMatrixLinearExistsPred280 c s y * (of v)ᵀ.det := fun y m => by
    rw [hg, IsMatrixLinearExistsPred280, ComplexAnalyticNs6.ComplexAnalyticNs104.matrix_det_eq_lem_94 (s := 1) (μ := 0) (x := fun i => s i y) (l := fun i => (fderiv ℂ (fun v => s i (c.pt v)) (c.cd y)).comp
      (LinearMap.toContinuousLinearMap (of v)ᵀ.mulVecLin)) (fun i => (one_mul _).symm) fun i u => by
        rw [one_mul, Pi.zero_apply, mul_zero, add_zero]; rfl, one_pow, one_mul]
    refine congrArg det (congrArg of (funext fun j => congrArg _ (funext fun i => ?_)))
    rw [← hβ, ← core_arithmetic_eq_lem_15176, deriv_eq_lem_210 c (h j).1.1 m]
    exact congrArg _ (mulVec_single_one (of v)ᵀ i).symm
  rw [mul_comm k]
  exact ⟨⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 (f := (of v)ᵀ.det • IsMatrixLinearExistsPred280 c s) ((CoreArithmeticNs3660 D).smul_mem F.1 _) fun y m => (e y m).trans (mul_comm _ _),
    fun γ i y m => by rw [e _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 i) m), e y m, F.2 γ i y m, mul_assoc]⟩, C * ‖(of v)ᵀ.det‖ ^ 2, fun y m => by
      rw [e y m, norm_mul, mul_pow, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (b y m) (sq_nonneg _)⟩
theorem log_eventually_lem_8 (nm : CoreArithmeticNs938) (a : D.MatrixLinearNs1498) (S : ℝ) : ∃ R, ∀ t : IsPolynomialRingsEqPred490 a.m ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ a.K, ∀ y, IsTensorLiouvilleMemPred2 D (G a t I) x y →
    matrixMatrixDef_4 D y * ‖D.detDef_26 (G a t I) x‖ ^ 2 ≤ S → ‖y‖ ≤ R := by
  obtain ⟨c, c0, nm⟩ := nm D.n
  obtain ⟨C, e, b, -⟩ := (combinatoricsGraphDef_36 D).2.2.2.2
  obtain ⟨R, hR⟩ := a.matrix_linear_exists_lem_198.1.isBounded.exists_norm_le
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, hμ⟩ := N.CoreArithmeticNs1438.exp_norm_exists_lem_6 D a.K a.matrix_linear_exists_lem_198.2 a.matrix_linear_exists_lem_198.1
  refine ⟨R + √(|C| * (1 + R) ^ e * S * c / μ), fun t t0 x m y tr s => ?_⟩
  have hx := a.matrix_linear_exists_lem_198.2 m
  have r := hR x m
  have abelianHeightsDef_526 := (norm_nonneg x).trans r
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := nm D le_rfl y tr.1 x hx
  have linear_recurrence_eq_lem_476 : 1 ≤ |C| * (1 + R) ^ e * matrixMatrixDef_4 D x := (b x hx).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg C)) (combinatorics_graph_le_lem_2564 hx).le)
  have linear_recurrence_eq_lem_486 := mvpoly_poly_tot_deg_exists_lem_12 hx (injDef_122 hx t0) (t := 2 * I.im) zero_le_one (by simp)
  have linear_recurrence_eq_lem_500 := artin_galois_eq_lem_2758 hx tr
  rw [ofReal_one, mul_one] at linear_recurrence_eq_lem_486
  rw [matrix_linear_eq_lem_12938 hx tr] at s
  have p0 := (norm_pos_iff.2 (combinatorics_graph_ne_zero_lem_42 hx tr)).trans_le linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_320 : matrixMatrixDef_4 D x ≤ S * rho D y x := (le_of_mul_le_mul_right (linear_recurrence_eq_lem_500.ge.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) linear_recurrence_eq_lem_486 2) n1.le).trans_eq (by ring))) p0).trans (mul_le_mul_of_nonneg_right s n1.le)
  have d := hμ x m (y - x)
  have c1 : (0 : ℝ) < c := by positivity
  have d0 : 0 ≤ derivDef_10 D x y / c := div_nonneg (le_trans (by positivity) d) c1.le
  have MatrixLinearNs2180 : 0 ≤ |C| * (1 + R) ^ e := by positivity
  generalize |C| * (1 + R) ^ e = T at linear_recurrence_eq_lem_476 MatrixLinearNs2180
  have linear_recurrence_eq_lem_844 : derivDef_10 D x y / c ≤ T * S := by
    linarith [mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_476.trans (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_320 MatrixLinearNs2180)) (add_nonneg zero_le_one d0),
      mul_le_mul_of_nonneg_left polynomial_rings_not_lem_24 (mul_nonneg MatrixLinearNs2180 (p0.le.trans s))]
  linarith [Real.le_sqrt_of_sq_le ((le_div_iff₀' core_arithmetic_ne_zero_lem_264).2 (d.trans ((div_le_iff₀ c1).1 linear_recurrence_eq_lem_844))), norm_sub_norm_le y x]
theorem norm_exists_lem_206 (nm : CoreArithmeticNs938) {a : D.MatrixLinearNs1498} (p : w * k ≠ 0) (l : AbelianHeightsNs112 a k f) {C' : ℝ} (h : ∀ y ∈ D.X, ‖f y ^ w‖ ≤ C' * ‖g y‖ ^ k) (C : ℝ) :
    ∃ R, ∀ y ∈ a.set, norm_integral_eq_of_measurable_lem D w g y < C → ‖y‖ ≤ R := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨R, r⟩ := log_eventually_lem_8 nm a (1 + (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2)
  refine ⟨R, fun y ⟨t, t0, x, m, tr⟩ s => r t t0 x m y tr ?_⟩
  have linear_recurrence_eq_lem_486 := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
    (l x m _ y (fun j => by simpa using t0 j) tr) w).trans ((norm_pow _ _).ge.trans (h y tr.1))) 2
  have linear_recurrence_eq_lem_500 := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ sqrt_norm_le_lem_8 s.le 2) k
  have matrixLinearDef_936 := (combinatorics_graph_le_lem_2564 tr.1).le
  rw [finrank_abs_zmod_eq_lem] at linear_recurrence_eq_lem_500
  change matrixMatrixDef_4 D y * ‖D.detDef_26 (D.e2 (a.sumDef_266 fun j => I * t j)) x‖ ^ 2 ≤ _
  generalize ‖D.detDef_26 (D.e2 (a.sumDef_266 fun j => I * t j)) x‖ = J at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_320 : (matrixMatrixDef_4 D y * J ^ 2) ^ (w * k) ≤ (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2 := (le_div_iff₀ (by positivity)).2
    (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (pow_nonneg matrixLinearDef_936 (w * k))).trans
      (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (sq_nonneg C')).trans_eq (by ring)))))
  exact (le_total _ 1).elim (fun q => q.trans (le_add_of_nonneg_right (by positivity))) fun q =>
    ((le_self_pow₀ q p).trans linear_recurrence_eq_lem_320).trans (le_add_of_nonneg_left zero_le_one)

theorem matrix_linear_prop_lem_1924 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (IsNormLePred22 : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (nm : CoreArithmeticNs938) : IsCompactEventuallyPred := fun D M w r z β J M0 d hz hβ => by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  refine and_assoc.1 ⟨core_arithmetic_prop_of_det_lem_8 finrankDef_12 IsNormLePred22 c M0 d (PolynomialRingsNs1568.CoreArithmeticNs1726.core_arithmetic_eq_lem_24248 IsPolyCoeffNatDegNeZeroPred combinatoricsGraphDef_12 c) hβ.2 (fun j => hz (J j)) fun _ => rfl, fun C polynomial_rings_lt_lem_158 h => ?_⟩
  obtain ⟨𝒞, f1, f2, linear_recurrence_eq_lem_228⟩ := IsNormLePred22 D M M0 d
  have n : ∀ y, ‖(‖z y‖ : ℂ)‖ = ‖z y‖ := fun y => by rw [norm_real, norm_norm]
  have : ∀ a ∈ 𝒞, ∃ R, ∀ y ∈ a.set, norm_integral_eq_of_measurable_lem D w (fun y => ‖z y‖) y < C → ‖y‖ ≤ R := fun a m => by
    obtain ⟨k, f, linear_recurrence_eq_lem_476, hf, l⟩ := linear_recurrence_eq_lem_228 a m
    obtain ⟨C', b⟩ := h k (f ^ w) ⟨(CoreArithmeticNs3660 D).pow_mem hf.1 w, fun γ i y m => by
      rw [Pi.pow_apply, Pi.pow_apply, hf.2 γ i y m, mul_pow, ← pow_mul, mul_comm k]⟩
    exact norm_exists_lem_206 nm (mul_pos polynomial_rings_lt_lem_158 linear_recurrence_eq_lem_476).ne' l (C' := C') (fun y m => by rw [n]; exact b y m) C
  choose! R hR using this
  obtain ⟨R', hR'⟩ := (f1.image R).bddAbove
  refine ⟨D.X ∩ closedBall 0 R', Set.inter_subset_left, (isCompact_closedBall _ _).inter_left (IsPolyCoeffNatDegNeZeroPred _ D.L _ D.mem).2.2.2.1,
    fun y m => not_lt.1 fun s => m.2 ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m.1
  refine ⟨γ⁻¹, inv_mem i, arithmeticAction γ y, ⟨polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 i) m.1, mem_closedBall_zero_iff.2 ((hR a ha _ q ?_).trans (hR' ⟨a, ha, rfl⟩))⟩, by
    rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]⟩
  rwa [core_arithmetic_eq_lem_5260 (combinatorics_graph_le_lem_676 i) m.1 (by
    rw [n, n, show z (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w • z y from funext fun l => (hz l).2 γ i y m.1, norm_smul, norm_pow]), norm_integral_eq_of_measurable_lem, n]

end PureShimura.CoreArithmeticNs3740.H
