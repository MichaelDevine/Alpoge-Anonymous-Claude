import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214.coefficientNorm

theorem artin_galois_eq_lem_56 {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {K : Set P}
    (hK : IsCompact K) (f : P → V → ℝ) (h : V → ℝ) (hf : Continuous fun p : P × V => f p.1 p.2) (hh : Continuous h)
    (f2 : ∀ p (r : ℝ) v, f p (r • v) = r ^ 2 * f p v) (h2 : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v)
    (pos : ∀ v ≠ 0, 0 < h v) : ∃ C, ∀ p ∈ K, ∀ v, f p v ≤ C * h v := by
  have ne : ∀ v ∈ sphere (0 : V) 1, v ≠ 0 := fun v core_arithmetic_eq_lem_15176 => ne_of_mem_sphere core_arithmetic_eq_lem_15176 one_ne_zero
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (f := fun p : P × V => f p.1 p.2 / h p.2)
    (hf.continuousOn.div (hh.comp continuous_snd).continuousOn fun p hp => (pos _ (ne _ hp.2)).ne')
  refine ⟨C, fun p hp v => ?_⟩
  by_cases core_arithmetic_eq_lem_15176 : v = 0
  · have e1 := f2 p 0 v
    have e2 := h2 0 v
    rw [zero_smul] at e1 e2
    rw [core_arithmetic_eq_lem_15176, e1, e2]
    simp
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 core_arithmetic_eq_lem_15176
    have m : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have e : f p (‖v‖⁻¹ • v) / h (‖v‖⁻¹ • v) ≤ C := hC ⟨(p, ‖v‖⁻¹ • v), ⟨hp, m⟩, rfl⟩
    rwa [f2, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero n0)), div_le_iff₀ (pos v core_arithmetic_eq_lem_15176)] at e

variable {n : ℕ}

theorem matrix_norm_sum_le_lem_8 (w : E n) : convexMeasureDef_628 1 w = ∑ j, ‖w j‖ ^ 2 := by
  simp only [convexMeasureDef_628, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem norm_le_lem_46 {A : E n →L[ℝ] E n} (h : ∀ w, convexMeasureDef_628 1 (A w) ≤ convexMeasureDef_628 1 w) : ‖A‖ ≤ n + 1 := by
  refine A.opNorm_le_bound (by positivity) fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := h w
  rw [matrix_norm_sum_le_lem_8, matrix_norm_sum_le_lem_8] at h1
  have h2 : ‖A w j‖ ^ 2 ≤ ∑ j, ‖A w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖A w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (by simp)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖w‖), mul_nonneg n0 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} {y : E n}

theorem matrix_linear_prop_lem_10 [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (h : DiffOnDiffStruct4) (hf : IsMatrixLinearEventuallyPred26 f y) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨O, hO, op, m⟩ := _root_.eventually_nhds_iff.1 hf
  exact ((h (E n) F f O op fun z hz => (hO z hz).differentiableWithinAt).contDiffAt (op.mem_nhds m)).restrict_scalars ℝ

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (hf : DifferentiableAt ℂ f y) (v : E n) :
    fderiv ℝ f y (I • v) = I • fderiv ℝ f y v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f y).map_smul I v

theorem matrix_linear_eq_zero_of_diff_lem (hf : DifferentiableAt ℂ f y) (k : Fin n) : polynomialRingsDef_2 k f y = 0 := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [polynomialRingsDef_2, e, matrix_linear_prop_of_mvpoly_poly_lem_16 hf, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem convex_measure_eq_of_norm_lem_8 (T : F →L[ℂ] F) (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y hf

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

theorem deriv_exists_lem_14 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.IsConvexMeasureEqPred148 f y = G.IsConvexMeasureEqPred148 f' y := by
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, h.fderiv_eq]

theorem cont_deriv_sum_eq_lem : ∃ Φ : (E n →L[ℝ] V) →+ V, ∀ f y, G.matrixLinearDef_544 f y = Φ (fderiv ℝ f y) := by
  refine ⟨AddMonoidHom.mk' (fun D => ∑ j, G.b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))))
    fun D D' => ?_, fun _ _ => rfl⟩
  simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib]
  abel

theorem matrix_linear_eq_zero_lem_708 (a b c : E n) : G.core_arithmetic_iff_lem_206 (a - b + c) = G.core_arithmetic_iff_lem_206 a - G.core_arithmetic_iff_lem_206 b + G.core_arithmetic_iff_lem_206 c := by
  simp only [ConvexMeasureNs1070.core_arithmetic_iff_lem_206, smul_add, smul_sub, map_add, map_sub]
  abel

theorem det_eq_zero_lem_16 : G.sumDef_80 0 = 0 := by simp [ConvexMeasureNs1070.sumDef_80, norm_sum_le_lem]

variable [FiniteDimensional ℂ V]

theorem sum_exists_of_lin_indep_lem (h2 : IsContDetNormEqPred) (h4 : IsDetNeZeroPred2) {B : E n →L[ℝ] E n} (hB : IsConvexMeasureEqPred100 B) (pos : 0 < B.det) (v : V) :
    G.q (G.Γ B v) (G.σ (pull B 1) (G.Γ B v)) / (pull B 1).det = G.q v (G.σ 1 v) := by
  obtain ⟨-, -, -, -, artin_galois_eq_lem_1364, -⟩ := h2 n V G
  obtain ⟨-, -, -, -, -, -, -, l⟩ := h4 n V G 1 Matrix.PosDef.one
  obtain ⟨-, d, -, -, s⟩ := l B hB pos.ne'
  have hs : G.σ (pull B 1) (G.Γ B v) = G.Γ B (G.σ 1 v) := (congrArg (fun T : V →L[ℂ] V => T v) s).symm
  rw [d, Matrix.det_one, mul_one, hs, artin_galois_eq_lem_1364, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne')]

theorem bound (h0 : IsDetNormNeZeroPred) (h2 : IsContDetNormEqPred) (h4 : IsDetNeZeroPred2) (h5 : IsConvexMeasureNeZeroPred8) : ∃ C, ∀ (g g' : CoreArithmeticNs1920 n)
    (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → IsConvexMeasureEqPred100 A → (∀ w, convexMeasureDef_628 g' (A w) ≤ convexMeasureDef_628 g w) →
      (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re := by
  obtain ⟨g1, g2, coreArithmeticDef_2204, -⟩ := h2 n V G
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := h0 n
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (G.q v (G.σ 1 v)).re := ⟨_, fun _ => rfl⟩
  have hc : Continuous h := by
    rw [funext hh]
    exact continuous_re.comp (G.q.continuous.clm_apply (G.σ 1).continuous)
  have hom : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v := fun r v => by
    have hs : r • v = (r : ℂ) • v := rfl
    rw [hh, hh, hs, map_smulₛₗ G.q, conj_ofReal, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, re_ofReal_mul, re_ofReal_mul]
    ring
  obtain ⟨C, hC⟩ := artin_galois_eq_lem_56 (isCompact_closedBall (0 : E n →L[ℝ] E n) (n + 1)) (fun A v => h (G.Γ A v)) h
    (hc.comp ((coreArithmeticDef_2204.continuous.comp continuous_fst).clm_apply continuous_snd)) hc
    (fun A r v => by rw [← hom]; exact congrArg h ((G.Γ A).map_smul (r : ℂ) v)) hom
    fun v core_arithmetic_eq_lem_15176 => by rw [hh]; exact (h5 n V G 1 Matrix.PosDef.one).2.2.1 v core_arithmetic_eq_lem_15176
  refine ⟨C, fun g g' A u hg hg' _ le => ?_⟩
  obtain ⟨-, -, B, CoreArithmeticNs3880, h_le_hyp_10052, -, e1, e2, pB, rfl⟩ := linear_recurrence_eq_lem_500 g hg
  obtain ⟨-, -, B', h_step_hyp_45726, h_step_hyp_60074, -, -, h_finrank_eq_hyp_16, h_step_hyp_62728, rfl⟩ := linear_recurrence_eq_lem_500 g' hg'
  have ap : ∀ (X Y : E n →L[ℝ] E n) (v : V), G.Γ Y (G.Γ X v) = G.Γ (X ∘L Y) v := fun X Y v =>
    (congrArg (fun T : V →L[ℂ] V => T v) (g2 X Y)).symm
  obtain ⟨v, rfl⟩ : ∃ v, u = G.Γ B' v := ⟨G.Γ h_step_hyp_45726 u, by rw [ap, h_finrank_eq_hyp_16, g1]; rfl⟩
  have e : G.Γ A (G.Γ B' v) = G.Γ B (G.Γ ((B' ∘L A) ∘L CoreArithmeticNs3880) v) := by
    rw [ap, ap, ContinuousLinearMap.comp_assoc _ CoreArithmeticNs3880, e2, ContinuousLinearMap.comp_id]
  rw [e, sum_exists_of_lin_indep_lem G h2 h4 h_le_hyp_10052 pB, sum_exists_of_lin_indep_lem G h2 h4 h_step_hyp_60074 h_step_hyp_62728, ← hh, ← hh]
  refine hC _ (mem_closedBall_zero_iff.2 (norm_le_lem_46 fun w => ?_)) v
  have l := le (CoreArithmeticNs3880 w)
  rw [((linear_recurrence_eq_lem_486 B h_le_hyp_10052).2.2.2.2.2 1).2.1, ((linear_recurrence_eq_lem_486 B' h_step_hyp_60074).2.2.2.2.2 1).2.1,
    show B (CoreArithmeticNs3880 w) = w from congrArg (fun T : E n →L[ℝ] E n => T w) e1] at l
  exact l

theorem matrix_linear_eq_lem_396 (h3 : IsSumEqZeroPred20) {A : E n →L[ℝ] E n} (hA : IsConvexMeasureEqPred100 A) (v : V) : G.Γ A (G.N v) = G.N (G.Γ A v) := by
  obtain ⟨-, -, -, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, -⟩ := h3 n V G
  have e := (core_arithmetic_le_lem_3474 A (MatrixLinearNs1444 n) (MatrixLinearNs1444 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1
  rw [combinatorics_graph_eq_lem_3330, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  exact congrArg (fun T : V →L[ℂ] V => -I • T v) e

theorem matrix_linear_eq_lem_1264 (h : IsConvexMeasureEqZeroPred2) {f : E n → V} {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    (2 : ℂ) • G.matrixLinearDef_544 f y = G.IsConvexMeasureEqPred148 f y - G.N (G.IsConvexMeasureEqPred148 f y) + G.IsConvexMeasureEqPred148 (fun z => G.N (f z)) y := by
  obtain ⟨-, -, -, -, e, -⟩ := h n V G f y hf
  have e' : G.IsConvexMeasureEqPred148 f y = G.sumDef_238 f y + G.matrixLinearDef_544 f y := rfl
  linear_combination (norm := module) e - e'

theorem matrix_linear_eq_lem_10966 (h3 : IsSumEqZeroPred20) {W : E n → E n} {f : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.core_arithmetic_iff_lem_206 (W z) (f z)) y := by
  have h_step_hyp_49610 : ∀ w, G.core_arithmetic_iff_lem_206 w = ∑ j, w j • G.a' j := fun w => ((h3 n V G).1 0 w).2.2.2
  simp only [h_step_hyp_49610, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (convex_measure_eq_of_norm_lem_8 (G.a' j) hf)

theorem split (h2 : IsContDetNormEqPred) (h3 : IsSumEqZeroPred20) (c : ℂ) {A : E n →L[ℝ] E n} (hA : IsConvexMeasureEqPred100 A) (w W W' : E n) (v : V) :
    c • G.Γ A (G.core_arithmetic_iff_lem_206 w v) =
      ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) + G.core_arithmetic_iff_lem_206 W (c • G.Γ A v) - c • G.Γ A (G.core_arithmetic_iff_lem_206 W' v) := by
  have e1 : ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) = c • G.Γ A (G.core_arithmetic_iff_lem_206 (w - A W + W') v) := by
    rw [((h3 n V G).1 0 (w - A W + W')).2.2.2, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
    simp only [ContinuousLinearMap.smul_apply, map_smul, mul_smul]
  have e2 : G.Γ A (G.core_arithmetic_iff_lem_206 (A W) v) = G.core_arithmetic_iff_lem_206 W (G.Γ A v) :=
    congrArg (fun T : V →L[ℂ] V => T v) (((h2 n V G).2.2.2.2.2 A hA).2.2.1 W)
  rw [e1, matrix_linear_eq_zero_lem_708, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub, e2, map_smul]
  module

variable (hO : DiffOnDiffStruct4) (h3 : IsSumEqZeroPred20) (hD : IsConvexMeasureEqZeroPred2) (hN : IsDerivEqPred10) {τ : E n → E n} {y : E n} (hτ : IsMatrixLinearEventuallyPred26 τ y)
include hO h3 hD hN hτ

theorem deriv_eq_lem_682 {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) :
    G.matrixLinearDef_544 (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.matrixLinearDef_544 f (τ y)) := by
  have sτ := matrix_linear_prop_lem_10 hO hτ
  have n1 := hN n V G f τ y sτ hf
  have polynomial_rings_not_lem_24 := hN n V G _ τ y sτ (convex_measure_eq_of_norm_lem_8 G.N hf)
  have ev : (fun z => G.N (G.Γ (fderiv ℝ τ z) (f (τ z)))) =ᶠ[𝓝 y] fun z => G.Γ (fderiv ℝ τ z) (G.N (f (τ z))) :=
    hτ.mono fun z hz => (matrix_linear_eq_lem_396 G h3 (matrix_linear_prop_of_mvpoly_poly_lem_16 hz) _).symm
  refine smul_right_injective V (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← map_smul, matrix_linear_eq_lem_1264 G hD n1.1, matrix_linear_eq_lem_1264 G hD hf, deriv_exists_lem_14 G ev, n1.2, polynomial_rings_not_lem_24.2, map_add, map_sub,
    matrix_linear_eq_lem_396 G h3 (matrix_linear_prop_of_mvpoly_poly_lem_16 hτ.self_of_nhds)]

theorem sum_eq_lem_20 {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) {ψ : E n → ℂ} (hψ : IsMatrixLinearEventuallyPred26 ψ y) :
    ContDiffAt ℝ ∞ (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      G.matrixLinearDef_544 (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y = ψ y • G.Γ (fderiv ℝ τ y) (G.matrixLinearDef_544 f (τ y)) := by
  have n1 := (hN n V G f τ y (matrix_linear_prop_lem_10 hO hτ) hf).1
  have h_step_hyp_9598 := matrix_linear_prop_lem_10 hO hψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e, -⟩ := hD n V G _ y n1
  refine ⟨h_step_hyp_9598.smul n1, ?_⟩
  rw [e ψ h_step_hyp_9598, deriv_eq_lem_682 G hO h3 hD hN hτ hf]
  simp only [matrix_linear_eq_zero_of_diff_lem hψ.self_of_nhds, zero_smul, Finset.sum_const_zero, add_zero]

theorem deriv_eq_zero_lem_114 (h2 : IsContDetNormEqPred) {W w W' : E n → E n} {φ : E n → ℂ} {u : E n → V} (hφ : IsMatrixLinearEventuallyPred26 φ y)
    (hu : ContDiffAt ℝ ∞ u (τ y)) (h0 : G.matrixLinearDef_544 u (τ y) = 0) :
    G.matrixLinearDef_544 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → IsMatrixLinearEventuallyPred26 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.core_arithmetic_iff_lem_206 (w z) (u (τ z)))) y ∧
        G.matrixLinearDef_544 (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.core_arithmetic_iff_lem_206 (w z) (u (τ z)))) y =
          G.sumDef_80 (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.sumDef_80 (fderiv ℝ W' (τ y)) (u (τ y)))) := by
  have linear_recurrence_eq_lem_476 := sum_eq_lem_20 G hO h3 hD hN hτ hu hφ
  have z0 : G.matrixLinearDef_544 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 := by rw [linear_recurrence_eq_lem_476.2, h0, map_zero, smul_zero]
  refine ⟨z0, fun hW hW' hH => ?_⟩
  have hj : ∀ j, IsMatrixLinearEventuallyPred26 (fun z => φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) y := fun j =>
    (Eventually.and hφ hH).mono fun z hz => hz.1.mul (differentiableAt_pi.1 hz.2 j)
  have bu : ∀ X : E n → E n, ContDiffAt ℝ ∞ X (τ y) →
      G.matrixLinearDef_544 (fun z => G.core_arithmetic_iff_lem_206 (X z) (u z)) (τ y) = G.sumDef_80 (fderiv ℝ X (τ y)) (u (τ y)) := fun X hX => by
    have e := ((hD n V G u (τ y) hu).2.2.2.2.2.2.2.2.2.2.2 X hX).1
    rwa [h0, map_zero, add_zero] at e
  have derivMvpolyPolyDef_2 : ∀ j, G.matrixLinearDef_544 (fun x => G.a' j (u x)) (τ y) = 0 := fun j => by
    have e := bu (fun _ => Pi.single j 1) contDiffAt_const
    rw [(hasFDerivAt_const _ _).fderiv, det_eq_zero_lem_16] at e
    exact e
  have T1 := fun j => sum_eq_lem_20 G hO h3 hD hN hτ (convex_measure_eq_of_norm_lem_8 (G.a' j) hu) (hj j)
  have h_eq_hyp_7822 := matrix_linear_eq_lem_10966 G h3 hW linear_recurrence_eq_lem_476.1
  have MatrixLinearNs352 := ((hD n V G _ y linear_recurrence_eq_lem_476.1).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rw [z0, map_zero, add_zero] at MatrixLinearNs352
  have PolynomialRingsNs1402 := sum_eq_lem_20 G hO h3 hD hN hτ (matrix_linear_eq_lem_10966 G h3 hW' hu) hφ
  rw [bu W' hW'] at PolynomialRingsNs1402
  have ev : (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.core_arithmetic_iff_lem_206 (w z) (u (τ z)))) =ᶠ[𝓝 y] fun z =>
      ∑ j, (φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) • G.Γ (fderiv ℝ τ z) (G.a' j (u (τ z))) +
        G.core_arithmetic_iff_lem_206 (W z) (φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) - φ z • G.Γ (fderiv ℝ τ z) (G.core_arithmetic_iff_lem_206 (W' (τ z)) (u (τ z))) :=
    hτ.mono fun z hz => split G h2 h3 _ (matrix_linear_prop_of_mvpoly_poly_lem_16 hz) _ _ _ _
  refine ⟨(((ContDiffAt.sum fun j _ => (T1 j).1).add h_eq_hyp_7822).sub PolynomialRingsNs1402.1).congr_of_eventuallyEq ev, ?_⟩
  obtain ⟨Φ, hΦ⟩ := cont_deriv_sum_eq_lem G
  have D := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((T1 j).1.differentiableAt (by simp)).hasFDerivAt).fun_add
    (h_eq_hyp_7822.differentiableAt (by simp)).hasFDerivAt).fun_sub (PolynomialRingsNs1402.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hΦ, ev.fderiv_eq, D, map_sub, map_add, map_sum, ← hΦ, ← hΦ, MatrixLinearNs352, PolynomialRingsNs1402.2,
    Finset.sum_eq_zero fun j _ => by rw [← hΦ, (T1 j).2, derivMvpolyPolyDef_2, map_zero, smul_zero], zero_add]

end ProjectiveVarieties.CoreArithmeticNs3214.coefficientNorm
