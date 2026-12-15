import Proofs.ComplexAnalytic.ArtinGaloisNs1316CoreArithmeticNs2910
import Proofs.CombinatoricsGraph.NMvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open PureShimura PureShimura.L Matrix Complex Filter Topology Metric MvPolynomial
open PureShimura.ComplexAnalyticNs6 (matrix_linear_eq_lem_128 deriv_eq_lem_138)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_mem_lem_1202)

theorem hom {r d : ℕ} {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : V r) :
    eval (fun i => c * x i) P = c ^ d * eval x P := by
  simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by rw [← h (mem_support_iff.1 hm)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring
theorem abelian_heights_le_lem_14 {b : ℕ} (h : ContainsSpecialLinear b) : 2 ^ (400 * b) ≤ A 1 b := by
  have := Nat.two_mul_sq_add_one_le_two_pow_two_mul (b / 2 + 1)
  have l : 2 ^ (2 * (b / 2 + 1)) ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right two_pos (by omega)
  have : 400 * b ≤ 2 * (b / 2 + 1) ^ 2 := by
    have a : b ≤ 2 * (b / 2 + 1) := by omega
    have c : 400 ≤ b / 2 + 1 := by unfold ContainsSpecialLinear at h; omega
    nlinarith [Nat.mul_le_mul c a]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (N.matrix_linear_mem_of_mvpoly_poly_lem_134 b)
theorem polynomial_rings_le_lem_1216 {b c j : ℕ} {x : ℝ} (h : 1 ≤ b) (l : b ≤ c) (l' : j ≤ c) (x0 : 0 ≤ x) : (b * (1 + x)) ^ j ≤ tensorPower c x := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast h
  have : (b : ℝ) ≤ c := by exact_mod_cast l
  exact (pow_le_pow_right₀ (by nlinarith) l').trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
variable {D : PolynomialRingsNs280}
theorem polynomial_rings_mem_of_has_deriv_deriv_lem (K : MatrixLinearNs826.CoreArithmeticNs812 D) {β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} (m : ∀ᶠ u in 𝓝 0, β u ∈ D.X) (a : AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0) :
    DifferentiableAt ℂ (fun u => K.cd (β u)) 0 :=
  ((MatrixLinearNs826.CoreArithmeticNs1408.polynomial_rings_exists_lem_10 K).differentiableAt.comp 0 a.differentiableAt).congr_of_eventuallyEq (m.mono fun u hu => by
    show K.cd (β u) = MatrixLinearNs826.CoreArithmeticNs1408.polynomial_rings_exists_lem_10 K (D.co D.y₀ (β u)); rw [← (K.bij.2 _ hu).2.2, MatrixLinearNs826.CoreArithmeticNs1408.core_arithmetic_eq_zero_lem_638])

theorem matrixLinearDef_1116 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (artinGaloisDef_132 : MatrixLinearNs826.IsArtinGaloisEqPred1432) : MvpolyPolyCoeffStruct60 := by
  intro D K M b k r θ J hb matrix_linear_le_lem_2338 mvpoly_poly_eq_zero_of_prime_val_lem linear_recurrence_eq_lem_476 coreArithmeticDef_352 IsCoreArithmeticEqPred2272 polynomial_rings_iff_lem_218 full nu W
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have wf : D.ArtinGaloisNs1316 M ((k + 1) * (K.N + 1) + 1) (CoreArithmeticNs2910 K θ J) := by rw [mul_comm]; exact wo D K.toComplexAnalyticNs30 M _ _ fun i => polynomial_rings_iff_lem_218 (J i)
  refine ⟨wf, ?_⟩
  have h_step_hyp_24770 : 65536 ≤ b := hb
  have N := (exp_le_lem_612 K).trans matrix_linear_le_lem_2338.1
  have n := matrix_linear_le_lem_2338.1
  obtain ⟨s, artin_galois_le_lem_2234, h1, sU, sZ, sh, co, ht, nz, hd⟩ := prime_val_lt_lem_2 K J finrankDef_12 (by omega) matrix_linear_le_lem_2338.1 mvpoly_poly_eq_zero_of_prime_val_lem coreArithmeticDef_352 (fun i => (polynomial_rings_iff_lem_218 i).1) wf.1 nu
  obtain ⟨e, Ψ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := mvpoly_poly_eq_zero_of_prime_val_lem.mid
  have m : CoreArithmeticNs2922 e Ψ := ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩
  have matrix_det_ne_zero_of_lin_indep_lem_4 : (b : ℝ) ≤ s.b := by rw [artin_galois_le_lem_2234]; exact_mod_cast b.le_succ
  obtain ⟨val_lt_lem_128, cG, h_computable_hyp_64, h_mem_hyp_3274, h_step_hyp_47984⟩ := core_arithmetic_prop_of_det_norm_lem K (ε := e) (Ψ := Ψ) (by omega) (by omega) (by omega) (fun i j l => by
    rw [norm_intCast]; exact le_trans (by exact_mod_cast matrix_linear_le_lem_2338.2 i j l) matrix_det_ne_zero_of_lin_indep_lem_4) (fun i p => ⟨(mvpoly_poly_eq_zero_of_prime_val_lem.sz.2 i p).1.trans matrix_det_ne_zero_of_lin_indep_lem_4,
      (mvpoly_poly_eq_zero_of_prime_val_lem.sz.2 i p).2.trans matrix_det_ne_zero_of_lin_indep_lem_4⟩) (fun i j => ⟨(val_fld_5106 i j).1.trans matrix_det_ne_zero_of_lin_indep_lem_4, (val_fld_5106 i j).2.trans matrix_det_ne_zero_of_lin_indep_lem_4⟩) co ht hd
  have U : ∀ v, v ∈ s.U ↔ v ∈ K.Ω ∧ coreArithmeticDef_20 K (k + 1) θ J (K.pt v) ≠ 0 := fun v => by rw [sU]; rfl
  have h_le_hyp_6934 : ∀ y ∈ D.X, coreArithmeticDef_20 K (k + 1) θ J y ≠ 0 → K.cd y ∈ s.U := fun y hy h =>
    (U _).2 ⟨(K.bij.2 y hy).1, by rwa [(K.bij.2 y hy).2.1]⟩
  have coreArithmeticDef_426 : ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, K.cd y ∈ s.U := fun y h =>
    h_le_hyp_6934 y h.1 (mul_ne_zero h.2.1 (pow_ne_zero _ h.2.2))
  have P := fun v core_arithmetic_eq_lem_15176 => IsConvexMeasureExistsPred2 K artinGaloisDef_260 m (nz v core_arithmetic_eq_lem_15176)
  have tendstoDef_18 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, arithmeticAction γ y ∈ D.X ∧ D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ≠ 0 ∧ coreArithmeticDef_20 K (k + 1) θ J (arithmeticAction γ y) =
      D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ ((k + 1) * ((k + 1) * (K.N + 1) + 1 + 1)) * coreArithmeticDef_20 K (k + 1) θ J y := fun γ g y hy => by
    obtain ⟨matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g)
    refine ⟨(matrix_linear_mem_lem_616 y hy).1, MatrixLinearNs826.CoreArithmeticNs1408.has_deriv_ne_zero_lem ch artinGaloisDef_260 hy matrix_linear_mem_lem_1776 (matrix_linear_mem_lem_616 y hy), ?_⟩
    rw [coreArithmeticDef_20, coreArithmeticDef_20, wf.2 γ g y hy, show θ (arithmeticAction γ y) (J 0) = _ from (polynomial_rings_iff_lem_218 (J 0)).2 γ g y hy, CombinatoricsGraphNs1064.IsAbsPropPred2]; ring
  have mv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ z, (∀ v ∈ s.U, K.cd (arithmeticAction γ (K.pt v)) ∈ s.U ∧ ((CombinatoricsGraphNs1064.IsAbsPropPred2 D γ - 1) ^ 3 = 0 → z = CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) ∧
      ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e (K.cd (arithmeticAction γ (K.pt v))) = z * ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e v ∧
      coreArithmeticDef_1510 K (coeff_abs_eq_zero_lem K θ J) e Ψ (K.cd (arithmeticAction γ (K.pt v))) * z = coreArithmeticDef_1510 K (coeff_abs_eq_zero_lem K θ J) e Ψ v ∧ zᵀ * matrix_linear_mem_lem_2370 D.L ℂ * z = matrix_linear_mem_lem_2370 D.L ℂ) ∧
      ∀ v ∈ s.U, ∀ q, towerBound K (coeff_abs_eq_zero_lem K θ J) e Ψ (K.cd (arithmeticAction γ (K.pt v))) q = towerBound K (coeff_abs_eq_zero_lem K θ J) e Ψ v q := fun γ g => by
    have a := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g
    have matrix_linear_mem_lem_1776 := (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 a).1
    have u := mul_nonsing_inv _ matrix_linear_mem_lem_1776.1
    have core_arithmetic_ne_zero_lem_572 : ∀ v ∈ s.U, K.cd (arithmeticAction γ (K.pt v)) ∈ s.U := fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := tendstoDef_18 γ g _ (K.bij.1 v ((U v).1 core_arithmetic_eq_lem_15176).1).1
      exact h_le_hyp_6934 _ mvpolyPolyDef_950 (prop_fld_68 ▸ mul_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_9840) ((U v).1 core_arithmetic_eq_lem_15176).2)
    have convexMeasureDef_126 : ∀ q : Fin K.N, ∀ x ∈ D.X, θ (arithmeticAction γ x) (J q.succ) / θ (arithmeticAction γ x) (J 0) = θ x (J q.succ) / θ x (J 0) := fun q x hx => by
      rw [show θ (arithmeticAction γ x) (J 0) = _ from (polynomial_rings_iff_lem_218 _).2 γ g x hx, show θ (arithmeticAction γ x) (J q.succ) = _ from (polynomial_rings_iff_lem_218 _).2 γ g x hx]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (tendstoDef_18 γ g x hx).2.1)
    have δ := fun v (core_arithmetic_eq_lem_15176 : v ∈ s.U) => @matrixDef_2 D K (coeff_abs_eq_zero_lem K θ J) v _ (K.artin_galois_prop_lem_1672 γ a v ((U v).1 core_arithmetic_eq_lem_15176).1).differentiableAt
      (fun q => ((ht q).matrix_linear_eq_lem_6810 _ (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176)).differentiableAt) (by
        filter_upwards [K.op.1.mem_nhds ((U v).1 core_arithmetic_eq_lem_15176).1] with w hw q
        have hx := (K.bij.1 w hw).1
        rw [coeff_abs_eq_zero_lem, (K.bij.2 _ (tendstoDef_18 γ g _ hx).1).2.1, convexMeasureDef_126 q _ hx, coeff_abs_eq_zero_lem]) (nz v core_arithmetic_eq_lem_15176) (nz _ (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176))
    have polynomial_rings_eq_lem_2330 : ∀ v ∈ s.U, schemesCurvesDef_666 K (coeff_abs_eq_zero_lem K θ J) (K.cd (arithmeticAction γ (K.pt v))) = CombinatoricsGraphNs1064.IsAbsPropPred2 D γ * schemesCurvesDef_666 K (coeff_abs_eq_zero_lem K θ J) v := fun v core_arithmetic_eq_lem_15176 =>
      core_arithmetic_eq_lem_13958 K artinGaloisDef_260 artinGaloisDef_132 (τ := fun q y => θ y (J q.succ) / θ y (J 0)) a convexMeasureDef_126 ((U v).1 core_arithmetic_eq_lem_15176).1 (fun q => (ht q).matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) fun q => (ht q).matrix_linear_eq_lem_6810 _ (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176)
    have matrix_linear_iff_lem_120 := fun v (core_arithmetic_eq_lem_15176 : v ∈ s.U) => rel K m (P v core_arithmetic_eq_lem_15176) (P _ (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176)) matrix_linear_mem_lem_1776.2 u (by
      rw [matrix_eq_lem_1374 (core_arithmetic_eq_lem_19466 K).1, matrix_eq_lem_1374 (core_arithmetic_eq_lem_19466 K).1, Matrix.mul_assoc, Matrix.mul_assoc]; exact polynomial_rings_eq_lem_2330 v core_arithmetic_eq_lem_15176) (by
      rw [convex_measure_eq_lem_28 K artinGaloisDef_260 (val_lt_lem_128.matrixLinearDef_510 (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176)) (nz _ (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176)), convex_measure_eq_lem_28 K artinGaloisDef_260 (val_lt_lem_128.matrixLinearDef_510 core_arithmetic_eq_lem_15176) (nz v core_arithmetic_eq_lem_15176), mulVec_smul, mulVec_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ v core_arithmetic_eq_lem_15176 (core_arithmetic_eq_lem_10620 K artinGaloisDef_260 (d := 0) (val_lt_lem_128.matrixLinearDef_510 core_arithmetic_eq_lem_15176)).1 (core_arithmetic_eq_lem_10620 K artinGaloisDef_260 (d := 0) (val_lt_lem_128.matrixLinearDef_510 (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176))).1
        (mem_of_superset (s.op.mem_nhds core_arithmetic_eq_lem_15176) polynomial_rings_eq_lem_2330) i, suppSumDef])
    refine ⟨_, fun v core_arithmetic_eq_lem_15176 => ⟨core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176, fun h => ?_, (matrix_linear_iff_lem_120 v core_arithmetic_eq_lem_15176).2⟩, fun v core_arithmetic_eq_lem_15176 q => ?_⟩
    · rw [mul_sub, matrix_linear_eq_lem_11208 m.c m.sumDef_200 (r := γ.1.map Int.cast) (by ext i j; simp [CombinatoricsGraphNs1064.IsAbsPropPred2]) (MatrixLinearNs2814.matrix_linear_mem_lem_2370 matrix_linear_mem_lem_1776.2 u) (matrix_linear_iff_lem_120 v core_arithmetic_eq_lem_15176).1 h, mul_one,
        sub_add_cancel]
    · rw [towerBound, δ v core_arithmetic_eq_lem_15176 (cG.matrixLinearDef_510 core_arithmetic_eq_lem_15176) (cG.matrixLinearDef_510 (core_arithmetic_ne_zero_lem_572 v core_arithmetic_eq_lem_15176)) (mem_of_superset (s.op.mem_nhds core_arithmetic_eq_lem_15176) fun w hw => (matrix_linear_iff_lem_120 w hw).2.1) q]
      exact matrix_eq_lem_1374 (matrix_linear_iff_lem_120 v core_arithmetic_eq_lem_15176).2.2.1 _
  have Y : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have nm := abelian_heights_le_lem_14 hb
  have poly : ∀ F, ConvexMeasureGenNs s 0 (300 * s.b) F → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ v ∈ s.U, F (K.cd (arithmeticAction γ (K.pt v))) = F v) →
      ∃ Q : MvPolynomial (Fin (r + 1)) ℂ, Q.totalDegree ≤ A 1 b ∧
        ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, F (K.cd y) = eval (mvpolyPolyIdealDef_138 K (k + 1) θ J y) Q := fun F c i => by
    obtain ⟨H, hH, q⟩ := c.2.1
    have q' : ∀ y ∈ D.X, coreArithmeticDef_20 K (k + 1) θ J y ≠ 0 → H (K.cd y) = F (K.cd y) * coreArithmeticDef_20 K (k + 1) θ J y ^ 2 ^ (300 * s.b) := fun y hy h => by
      rw [← q _ (h_le_hyp_6934 y hy h), (sh _).1, (K.bij.2 y hy).2.1]
    generalize hc : 2 ^ (300 * s.b) = c at q'
    obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred⟩ := full (((k + 1) * (K.N + 1) + 1 + 1) * (c + 1)) (fun y => H (K.cd y) * coreArithmeticDef_20 K (k + 1) θ J y)
      ⟨core_arithmetic_mem_lem_1202 ((h1 _).1 (mul_mem hH s.hh.1)) fun y hy => by rw [Pi.mul_apply, (sh _).1, (K.bij.2 y hy).2.1], fun γ g y hy => by
        obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := tendstoDef_18 γ g y hy
        by_cases h : coreArithmeticDef_20 K (k + 1) θ J y = 0
        · simp only [prop_fld_68, h, mul_zero]
        · have := i γ g _ (h_le_hyp_6934 y hy h)
          rw [(K.bij.2 y hy).2.1] at this
          show H _ * _ = _ * (H _ * _)
          rw [q' y hy h, q' _ mvpolyPolyDef_950 (prop_fld_68 ▸ mul_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_9840) h), this, prop_fld_68, ← mul_assoc (k + 1), pow_mul, CombinatoricsGraphNs1064.IsAbsPropPred2]; ring⟩
    refine ⟨rename Fin.succ Q * X 0 ^ (c + 1), (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans
      CoreArithmeticNs1878.totalDegree_le) (totalDegree_X_pow _ _).le).trans (le_trans ?_ nm)), fun y h => ?_⟩
    · have c1 : c + 1 ≤ 2 ^ (390 * b) := hc ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
      have c2 : (k + 1) * (K.N + 1) + 1 + 1 + 1 ≤ 2 ^ (10 * b) := (euclid_norm_eq_lem_8 (by omega) coreArithmeticDef_352 N).1.trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [← Nat.succ_mul, show 400 * b = 10 * b + 390 * b by omega, pow_add]
      exact Nat.mul_le_mul c2 c1
    · obtain ⟨hy, n0, n1 : CoreArithmeticNs2910 K θ J y ≠ 0⟩ := h
      have a := IsValProdExistsPred y hy
      have a' := hom CoreArithmeticNs1878 (θ y (J 0)) fun i => θ y i / θ y (J 0)
      simp only [mul_div_cancel₀ _ n0] at a'
      rw [q' y hy (mul_ne_zero n0 (pow_ne_zero _ n1)), a', coreArithmeticDef_20, mul_assoc, ← pow_succ, pow_mul, pow_succ' (θ y (J 0)), mul_pow,
        mul_pow, mul_left_comm, mul_assoc, mul_right_inj' (pow_ne_zero _ n0)] at a
      rw [map_mul, eval_rename, map_pow, eval_X, mvpolyPolyIdealDef_138, Fin.cons_zero, div_pow, ← mul_div_assoc,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ n1)), a, mul_comm]
      rfl
  have matrixLinearDef_1292 : ∀ F, ConvexMeasureGenNs s 0 (300 * s.b) F → ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D (fun x => F (K.cd x)) y ∧
      ‖F (K.cd y)‖ ≤ tensorPower (A 1 b) (‖y‖ + ‖mvpolyPolyIdealDef_138 K (k + 1) θ J y‖) := fun F c y h => by
    refine ⟨(MatrixLinearNs826.CoreArithmeticNs1408.core_arithmetic_iff_lem_150 K h.1).2 ((c.matrix_linear_eq_lem_6810 _ (coreArithmeticDef_426 y h)).congr ?_), (c.2.2 _ (sZ ▸ coreArithmeticDef_426 y h) _ (mem_closedBall_self (by simp))).trans ?_⟩
    · filter_upwards [K.op.1.mem_nhds (K.bij.2 y h.1).1] with w hw
      rw [(K.bij.1 w hw).2]
    · rw [(sh _).2, (K.bij.2 y h.1).2.1, ← pow_mul, ← pow_mul, ← pow_add]
      refine polynomial_rings_le_lem_1216 (by omega) (le_trans (by omega) ((Nat.lt_two_pow_self (n := 400 * b)).le.trans nm)) (le_trans ?_ nm) (by positivity)
      exact (Nat.mul_le_mul_right _ Y).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  choose! z matrix_linear_exists_of_finrank_matrix_lem h_mem_hyp_1466 using mv
  choose Ω h_step_hyp_15366 h_step_hyp_39742 using fun q i j => poly _ (h_mem_hyp_3274 q i j) fun γ g v core_arithmetic_eq_lem_15176 => congrFun (congrFun (h_mem_hyp_1466 γ g v core_arithmetic_eq_lem_15176 q) i) j
  choose Γ h_step_hyp_58414 h_step_hyp_22958 using fun i j => poly _ (h_step_hyp_47984 i j) fun γ g v core_arithmetic_eq_lem_15176 => congrFun (congrFun (by
    obtain ⟨-, -, a, -, c⟩ := matrix_linear_exists_of_finrank_matrix_lem γ g v core_arithmetic_eq_lem_15176
    rw [mul_assoc] at c
    simp only [a, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matrix_linear_mem_lem_2370 D.L ℂ), matrix_eq_lem_1374 c] :
      (ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e (K.cd (arithmeticAction γ (K.pt v))))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e (K.cd (arithmeticAction γ (K.pt v))) =
        (ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e v)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e v) i) j
  let σ := (Fintype.equivFin (LinearRecurrenceNs138 K.N ⊕ Fin D.n)).symm
  refine ⟨_, fun y => (ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e (K.cd y)).submatrix id σ, fun y => (coreArithmeticDef_1510 K (coeff_abs_eq_zero_lem K θ J) e Ψ (K.cd y)).submatrix σ id,
    (CoreArithmeticNs38 K).submatrix σ σ, (ArtinGaloisNs46 K).submatrix σ id, ⟨?_, fun y h i j => ⟨(matrixLinearDef_1292 _ (cG i (σ j)) y h).1, (matrixLinearDef_1292 _ (h_computable_hyp_64 (σ j) i) y h).1⟩⟩,
    fun γ g u y h => ?_, fun y h => ⟨?_, congrArg (·.submatrix σ id) (matrix_eq_lem_1780 K), fun v => ?_, fun v => ?_⟩,
    ⟨fun l => of fun i j => ∑ q with (J q.succ).succ = l, Ω q (σ i) (σ j), fun l i j => totalDegree_finsetSum_le
      (s := Finset.univ.filter fun q : Fin K.N => (J q.succ).succ = l) (f := fun q => Ω q (σ i) (σ j)) fun q _ => h_step_hyp_15366 _ _ _,
      fun β e1 e2 i j => ?_⟩, ⟨of fun i j => Γ (σ i) (σ j), fun i j => h_step_hyp_58414 (σ i) (σ j), fun y h => Matrix.ext fun i j => h_step_hyp_22958 (σ i) (σ j) y h⟩,
    fun y h i j => ⟨(matrixLinearDef_1292 _ (cG i (σ j)) y h).2, (matrixLinearDef_1292 _ (h_computable_hyp_64 (σ j) i) y h).2⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left n _).trans ((euclid_norm_eq_lem_8 (by omega) coreArithmeticDef_352 N).2.1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans nm))
  · obtain ⟨-, a1, a2, a3, -⟩ := matrix_linear_exists_of_finrank_matrix_lem γ g _ (coreArithmeticDef_426 y h)
    rw [(K.bij.2 y h.1).2.1, a1 u] at a2 a3
    exact ⟨congrArg (·.submatrix id σ) a2, congrArg (·.submatrix σ id) a3⟩
  · exact (submatrix_mul_equiv _ _ _ σ _).trans (mvpoly_poly_eq_lem K m (P _ (coreArithmeticDef_426 y h)))
  · beta_reduce
    rw [submatrix_mul_equiv]
    exact (convexMeasureDef_370 K artinGaloisDef_260 ch h.1 v).1.trans (IsMatrixLinearLePred K m (P _ (coreArithmeticDef_426 y h)) v).1
  · beta_reduce
    rw [submatrix_mul_equiv]
    refine ((convexMeasureDef_370 K artinGaloisDef_260 ch h.1 v).2.trans (IsMatrixLinearLePred K m (P _ (coreArithmeticDef_426 y h)) v).2).trans ⟨fun ⟨u, a⟩ => ⟨u ∘ σ, ?_⟩, fun ⟨u, a⟩ => ⟨u ∘ σ.symm, ?_⟩⟩
    · rw [submatrix_mulVec_equiv, Function.comp_assoc u, σ.self_comp_symm]; exact a
    · rw [submatrix_mulVec_equiv] at a; exact a
  · have h := e1.self_of_nhds
    have core_arithmetic_eq_lem_15176 := coreArithmeticDef_426 _ h
    have val_iff_lem_160 := (polynomial_rings_mem_of_has_deriv_deriv_lem K (e1.mono fun _ => And.left) e2).hasDerivAt
    generalize deriv (fun u => K.cd (β u)) 0 = d at val_iff_lem_160
    have dt : ∀ q : Fin K.N, deriv (fun u => mvpolyPolyIdealDef_138 K (k + 1) θ J (β u) (J q.succ).succ) 0 = (matrix_linear_eq_lem_128 (coeff_abs_eq_zero_lem K θ J) (K.cd (β 0)) *ᵥ d) q :=
      fun q => by
        rw [← deriv_eq_lem_138, ← (((ht q).matrix_linear_eq_lem_6810 _ core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 val_iff_lem_160).deriv]
        refine EventuallyEq.deriv_eq (e1.mono fun u hu => ?_)
        show _ = coeff_abs_eq_zero_lem K θ J q (K.cd (β u))
        rw [coeff_abs_eq_zero_lem, (K.bij.2 _ hu.1).2.1]; rfl
    have matrix_linear_le_lem_2338 : (∑ l, deriv (fun u => mvpolyPolyIdealDef_138 K (k + 1) θ J (β u) l) 0 • (of fun i j => ∑ q with (J q.succ).succ = l,
        Ω q (σ i) (σ j)).map (eval (mvpolyPolyIdealDef_138 K (k + 1) θ J (β 0)))) =
        (coreArithmeticDef_1510 K (coeff_abs_eq_zero_lem K θ J) e Ψ (K.cd (β 0)) * convexMeasureDef_96 (ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e) (K.cd (β 0)) d).submatrix σ σ := by
      have mvpoly_poly_det_exists_lem_2 : convexMeasureDef_96 (ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e) (K.cd (β 0)) d = ∑ q, (matrix_linear_eq_lem_128 (coeff_abs_eq_zero_lem K θ J) (K.cd (β 0)) *ᵥ d) q •
          convexMeasureDef_96 (ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e) (K.cd (β 0)) ((matrix_linear_eq_lem_128 (coeff_abs_eq_zero_lem K θ J) (K.cd (β 0)))⁻¹ᵀ q) := by
        ext i j
        conv_lhs => rw [← one_mulVec d, ← nonsing_inv_mul _ (nz _ core_arithmetic_eq_lem_15176).isUnit, ← mulVec_mulVec, mulVec_eq_sum]
        simp only [convexMeasureDef_96, of_apply, map_sum, Matrix.sum_apply, op_smul_eq_smul, map_smul, Matrix.smul_apply]
      ext i j
      rw [mvpoly_poly_det_exists_lem_2, Matrix.mul_sum, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.sum_fiberwise Finset.univ fun q : Fin K.N => (J q.succ).succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, map_apply, of_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← (Finset.mem_filter.1 hq).2, dt, ← h_step_hyp_39742 q _ _ _ h, Matrix.mul_smul]; rfl
    refine ((cG.matrixLinearDef_510 core_arithmetic_eq_lem_15176 i (σ j)).hasFDerivAt.comp_hasDerivAt 0 val_iff_lem_160).deriv.trans (Eq.symm ?_)
    refine (congrArg (fun X : CombinatoricsGraphNs978 _ => ((ArtinGaloisNs516 K (coeff_abs_eq_zero_lem K θ J) e (K.cd (β 0))).submatrix id σ * X : matrixDef_346 _ _) i j) matrix_linear_le_lem_2338).trans ?_
    beta_reduce
    rw [submatrix_mul_equiv, matrix_eq_lem_1374 (show ArtinGaloisNs516 K _ e _ * coreArithmeticDef_1510 K _ e Ψ _ = 1 from mvpoly_poly_eq_lem K m (P _ core_arithmetic_eq_lem_15176)), Matrix.one_mul]; rfl

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
