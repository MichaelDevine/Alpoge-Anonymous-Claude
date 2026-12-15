import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs740.ConvexMeasureNs1124

open Arithmetic2.Hyperbolic

variable {N : ℕ}

theorem tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem cont_eq_lem_50 : ContDiff ℝ 2 (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem convex_measure_eq_lem_5636 {Y W : ℂ → Space2 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) : ContDiffAt ℝ 2 (fun t => star (Y t) ⬝ᵥ W t) z := by
  simp only [dotProduct]
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun t => Y t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hY
  have h2 : ContDiffAt ℝ 2 (fun t => W t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hW
  have h3 : ContDiffAt ℝ 2 (fun t => starRingEnd ℂ (Y t i)) z :=
    conjCLE.contDiff.contDiffAt.comp z h1
  exact h3.mul h2

theorem convex_measure_eq_lem_2602 {Y W : ℂ → Space2 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) (h0 : Y z ≠ 0) : ContDiffAt ℝ 2 (fun t => matrixNormDef (Y t) (W t)) z := by
  unfold matrixNormDef
  have h_mem_hyp_2592 : ContDiffAt ℝ 2 (fun t => matrixNormSumDef (Y t)) z := cont_eq_lem_50.contDiffAt.comp z hY
  have val_fld_2744 : ContDiffAt ℝ 2 (fun t => matrixNormSumDef (W t)) z := cont_eq_lem_50.contDiffAt.comp z hW
  have hd : ContDiffAt ℝ 2 (fun t => ‖star (Y t) ⬝ᵥ W t‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (convex_measure_eq_lem_5636 hY hW)
  exact ((h_mem_hyp_2592.mul val_fld_2744).sub hd).div (h_mem_hyp_2592.pow 2) (pow_ne_zero 2 (tensor_liouville_lt_lem_26 h0).ne')

theorem log_eq_lem_40 {Y : ℂ → Space2 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z) (h0 : Y z ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (matrixNormSumDef (Y t))) z :=
  (cont_eq_lem_50.contDiffAt.comp z hY).log (tensor_liouville_lt_lem_26 h0).ne'

theorem deriv_eq_of_diff_lem_18 {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun t => (f t : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun t => (f t : ℂ)) = ofRealCLM ∘ f from rfl, h]
  simp

theorem convex_measure_eq_of_diff_lem_8 {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivDef_32 (fun t => (f t : ℂ)) z 1 = starRingEnd ℂ (derivDef_8 (fun t => (f t : ℂ)) z 1) := by
  simp only [derivDef_32, derivDef_8, deriv_eq_of_diff_lem_18 hf, smul_eq_mul, mul_one, map_div₀, map_sub, map_mul,
    conj_ofReal, conj_I, map_ofNat]
  ring


theorem convex_measure_eq_lem_1930 {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    derivDef_32 (fun t => derivDef_8 (fun s => (f s : ℂ)) t 1) z 1 = (derivDef_60 f z 1 : ℂ) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have heq : (fun t => derivDef_8 (fun s => (f s : ℂ)) t 1) =ᶠ[𝓝 z]
      fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ)) := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with t ht
    simp only [derivDef_8, deriv_eq_of_diff_lem_18 ht, smul_eq_mul, mul_one]
    ring
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ w : ℂ, HasFDerivAt (fun t => ((fderiv ℝ f t w : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip w)) z :=
    fun w => ofRealCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const w z))
  have hB : HasFDerivAt (fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ))) _ z :=
    ((hA 1).sub ((hA I).const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsymm := (hf.isSymmSndFDerivAt (by simp)) 1 I
  simp only [derivDef_32, heq.fderiv_eq, hB.fderiv, derivDef_60]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, ofRealCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    zero_add, mul_one]
  rw [hsymm]
  push_cast
  linear_combination (-((fderiv ℝ (fderiv ℝ f) z I I : ℝ) : ℂ) / 4) * I_mul_I

theorem log_eq_lem_152 (hL : IsMatrixExistsPred148) (hR : CoreArithmeticStruct482) {X : ℂ → Space2 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) : derivDef_60 (fun t => Real.log (matrixNormSumDef (X t))) z 1 = matrixNormDef (X z) (deriv X z) := by
  have h2 : ContDiffAt ℝ 2 (fun y : Space2 N => Real.log (matrixNormSumDef y)) (X z) :=
    cont_eq_lem_50.contDiffAt.log (tensor_liouville_lt_lem_26 h0).ne'
  have h := hL.2.1 ℂ (Space2 N) (fun y => Real.log (matrixNormSumDef y)) X z 1 h2 hX
  rw [show (fun t => Real.log (matrixNormSumDef (X t))) = (fun y : Space2 N => Real.log (matrixNormSumDef y)) ∘ X from rfl, h]
  exact ((hR N 0).2 (X z) h0).2 (fderiv ℂ X z 1) |>.1

theorem cont_deriv_eq_lem_12 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => derivDef_8 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [derivDef_8]
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem cont_deriv_eq_lem_20 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => derivDef_32 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [derivDef_32]
  exact ((h.clm_apply continuousAt_const).add
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem deriv_eq_lem_432 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun t => derivDef_8 g t 1) z := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  simp only [derivDef_8]
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2


theorem polynomial_rings_le_lem_1180 (y : Space2 N) : 0 ≤ matrixNormSumDef y := Finset.sum_nonneg fun _ _ => by positivity

theorem complex_analytic_le_of_analytic_lem {X : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    matrixNormSumDef (X z) ≤ 1 := by
  set L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).symm
  have hn : ∀ t, ‖L (X t)‖ ^ 2 = matrixNormSumDef (X t) := fun t => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, matrixNormSumDef]
  have hd : DiffContOnCl ℂ (fun t => L (X t)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun t ht => (L.differentiableAt.comp t (hX t ht).differentiableAt).differentiableWithinAt
  have hC : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖L (X t)‖ ≤ 1 := by
    intro t ht
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 := hS t ht
    rw [← hn] at h1
    nlinarith [norm_nonneg (L (X t))]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hC
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [← hn]
  nlinarith [norm_nonneg (L (X z))]

theorem deriv_log_le_of_analytic_lem {X : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (h_step_hyp_61424 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) (hS : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ fderiv ℝ (fun t => Real.log (matrixNormSumDef (X t))) z z := by
  have h_mem_hyp_3330 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hmax : IsMaxOn (fun t => Real.log (matrixNormSumDef (X t))) (closedBall 0 1) z := by
    refine isMaxOn_iff.2 fun t ht => ?_
    rw [hS z hz, Real.log_one]
    exact Real.log_nonpos (polynomial_rings_le_lem_1180 _) (complex_analytic_le_of_analytic_lem hX hS ht)
  have hdiff : DifferentiableAt ℝ (fun t => Real.log (matrixNormSumDef (X t))) z :=
    (log_eq_lem_40 ((hX z h_mem_hyp_3330).contDiffAt.restrict_scalars ℝ) (h_step_hyp_61424 z h_mem_hyp_3330)).differentiableAt
      (by norm_num)
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall 0 1).segment_subset h_mem_hyp_3330 (mem_closedBall_self zero_le_one)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at h
  linarith


theorem deriv_eq_of_diff_lem_34 (c : ℝ) {l : ℂ → ℝ} {z : ℂ} (hl : DifferentiableAt ℝ l z) :
    ((c : ℂ) * derivDef_8 (fun t => (l t : ℂ)) z 1 * z).re = c * fderiv ℝ l z z / 2 := by
  have matrixLinearDef_1242 : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  have hz : fderiv ℝ l z z = z.re * fderiv ℝ l z 1 + z.im * fderiv ℝ l z I := by
    rw [congrArg (fderiv ℝ l z) matrixLinearDef_1242, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  simp only [derivDef_8, deriv_eq_of_diff_lem_18 hl, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem log_integral_le_of_analytic_lem (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) (hR : CoreArithmeticStruct482)
    (X V : ℂ → Space2 N) (A : ℝ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_step_hyp_61424 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1 ∧ matrixNormDef (X z) (V z) ≤ A) :
    ∫ z in ball (0 : ℂ) 1, 2 * (derivDef_8 (fun t => (matrixNormDef (X t) (V t) : ℂ)) z 1 *
        derivDef_32 (fun t => (Real.log (matrixNormSumDef (X t)) : ℂ)) z 1).re ≤
      2 * A * (∫ z in ball (0 : ℂ) 1, matrixNormDef (X z) (deriv X z)) -
        2 * ∫ z in ball (0 : ℂ) 1, matrixNormDef (X z) (V z) * matrixNormDef (X z) (deriv X z) := by
  set F : ℂ → ℝ := fun t => matrixNormDef (X t) (V t) with h_step_hyp_33128
  set l : ℂ → ℝ := fun t => Real.log (matrixNormSumDef (X t)) with h_step_hyp_316
  set e : ℂ → ℝ := fun t => matrixNormDef (X t) (deriv X t) with h_step_hyp_48986
  set G : ℂ → ℂ := fun t => derivDef_8 (fun s => (l s : ℂ)) t 1 with h_step_hyp_17858
  set R : ℂ → ℝ := fun t => (derivDef_8 (fun s => (F s : ℂ)) t 1 * derivDef_32 (fun s => (l s : ℂ)) t 1).re
    with h_eq_hyp_7114
  have h_step_hyp_62182 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z :=
    fun z hz => (hX z hz).contDiffAt.restrict_scalars ℝ
  have hVr : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 V z :=
    fun z hz => (hV z hz).contDiffAt.restrict_scalars ℝ
  have val_fld_2760 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z :=
    fun z hz => convex_measure_eq_lem_2602 (h_step_hyp_62182 z hz) (hVr z hz) (h_step_hyp_61424 z hz)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 l z :=
    fun z hz => log_eq_lem_40 (h_step_hyp_62182 z hz) (h_step_hyp_61424 z hz)
  have matrix_linear_eq_lem_6442 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 e z :=
    fun z hz => convex_measure_eq_lem_2602 (h_step_hyp_62182 z hz) ((hX z hz).deriv.contDiffAt.restrict_scalars ℝ) (h_step_hyp_61424 z hz)
  have h_mem_hyp_4334 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (F t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (val_fld_2760 z hz)
  have h_mem_hyp_3234 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (l t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (polynomial_rings_mem_of_mvpoly_poly_lem_170 z hz)
  have val_fld_2938 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => deriv_eq_lem_432 (h_mem_hyp_3234 z hz)
  have hg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z :=
    fun z hz => (contDiffAt_const.sub ((h_mem_hyp_4334 z hz).of_le (by norm_num))).mul (val_fld_2938 z hz)
  have matrix_linear_exists_lem_288 : ∀ z ∈ closedBall (0 : ℂ) 1,
      (derivDef_32 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re = (A - F z) * e z - R z := by
    intro z hz
    have hu : HasFDerivAt (fun t => (A : ℂ) - (F t : ℂ)) (-(fderiv ℝ (fun t => (F t : ℂ)) z)) z :=
      ((h_mem_hyp_4334 z hz).differentiableAt (by norm_num)).hasFDerivAt.const_sub (A : ℂ)
    have core_arithmetic_eq_lem_15176 : HasFDerivAt G (fderiv ℝ G z) z := ((val_fld_2938 z hz).differentiableAt (by norm_num)).hasFDerivAt
    have matrix_linear_eq_lem_5466 : derivDef_32 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1 =
        ((A : ℂ) - F z) * derivDef_32 G z 1 - G z * derivDef_32 (fun t => (F t : ℂ)) z 1 := by
      have hm : HasFDerivAt (fun t => ((A : ℂ) - (F t : ℂ)) * G t) _ z := hu.mul core_arithmetic_eq_lem_15176
      unfold derivDef_32
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have h_step_hyp_24042 : derivDef_32 G z 1 = (e z : ℂ) := by
      rw [h_step_hyp_17858, convex_measure_eq_lem_1930 (polynomial_rings_mem_of_mvpoly_poly_lem_170 z hz), log_eq_lem_152 hL hR (hX z hz) (h_step_hyp_61424 z hz)]
    have h_diff_hyp_104 := convex_measure_eq_of_diff_lem_8 ((val_fld_2760 z hz).differentiableAt (by norm_num))
    have h_diff_hyp_84 : G z = starRingEnd ℂ (derivDef_32 (fun t => (l t : ℂ)) z 1) := by
      rw [convex_measure_eq_of_diff_lem_8 ((polynomial_rings_mem_of_mvpoly_poly_lem_170 z hz).differentiableAt (by norm_num)), Complex.conj_conj]
    rw [matrix_linear_eq_lem_5466, h_step_hyp_24042, h_diff_hyp_104, h_diff_hyp_84, ← map_mul]
    simp only [h_eq_hyp_7114, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  have hI : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) → IntegrableOn f (ball 0 1) :=
    fun f hf => (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have artin_galois_eq_lem_7246 : ContinuousOn e (closedBall 0 1) := fun z hz => (matrix_linear_eq_lem_6442 z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz => (val_fld_2760 z hz).continuousAt.continuousWithinAt
  have h_le_hyp_12520 : ContinuousOn R (closedBall 0 1) := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((cont_deriv_eq_lem_12 ((h_mem_hyp_4334 z hz).of_le (by norm_num))).mul
      (cont_deriv_eq_lem_20 ((h_mem_hyp_3234 z hz).of_le (by norm_num))))).continuousWithinAt
  have hS2 := hG.2 _ hg1
  have hci : CircleIntegrable (fun t => ((A : ℂ) - (F t : ℂ)) * G t * t) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (((hg1 z (sphere_subset_closedBall hz)).continuousAt).mul continuousAt_id).continuousWithinAt
  have hdc : ContinuousOn (fun z => derivDef_32 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (closedBall 0 1) :=
    fun z hz => (cont_deriv_eq_lem_20 (hg1 z hz)).continuousWithinAt
  have hdi : IntegrableOn (fun z => derivDef_32 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (ball 0 1) :=
    (hdc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have sum_le_lem_332 : 0 ≤ ∫ z in ball (0 : ℂ) 1, (derivDef_32 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re := by
    have core_arithmetic_eq_of_has_deriv_lem_2 := integral_re hdi
    simp only [RCLike.re_to_complex] at core_arithmetic_eq_of_has_deriv_lem_2
    rw [core_arithmetic_eq_of_has_deriv_lem_2, hS2, Complex.re_ofReal_mul]
    apply mul_nonneg Real.pi_pos.le
    rw [← Complex.reCLM_apply, ← reCLM.circleAverage_comp_comm hci]
    apply Real.circleAverage_nonneg_of_nonneg
    intro t ht
    rw [abs_one] at ht
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((A : ℂ) - (F t : ℂ)) = ((A - F t : ℝ) : ℂ) by push_cast; rfl]
    rw [deriv_eq_of_diff_lem_34 _ ((polynomial_rings_mem_of_mvpoly_poly_lem_170 t (sphere_subset_closedBall ht)).differentiableAt (by norm_num))]
    have h1 := deriv_log_le_of_analytic_lem hX h_step_hyp_61424 (fun z hz => (hS z hz).1) ht
    have h2 := sub_nonneg.2 (hS t ht).2
    exact div_nonneg (mul_nonneg h2 h1) zero_le_two
  have h_integral_hyp_50 : ∫ z in ball (0 : ℂ) 1, (derivDef_32 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re =
      ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz => matrix_linear_exists_lem_288 z (ball_subset_closedBall hz)
  have hsplit : ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) =
      A * (∫ z in ball (0 : ℂ) 1, e z) - (∫ z in ball (0 : ℂ) 1, F z * e z) -
        ∫ z in ball (0 : ℂ) 1, R z := by
    have h_step_hyp_12108 : ContinuousOn (fun z => (A - F z) * e z) (closedBall 0 1) :=
      (continuousOn_const.sub hFc).mul artin_galois_eq_lem_7246
    rw [integral_sub (hI _ h_step_hyp_12108) (hI _ h_le_hyp_12520)]
    have h_eq_hyp_9734 : (fun z => (A - F z) * e z) = fun z => A * e z - F z * e z := by
      funext z
      ring
    rw [h_eq_hyp_9734, integral_sub (hI (fun z => A * e z) (continuousOn_const.mul artin_galois_eq_lem_7246))
      (hI (fun z => F z * e z) (hFc.mul artin_galois_eq_lem_7246)), integral_const_mul]
  show ∫ z in ball (0 : ℂ) 1, 2 * R z ≤ 2 * A * (∫ z in ball (0 : ℂ) 1, e z) -
    2 * ∫ z in ball (0 : ℂ) 1, F z * e z
  rw [integral_const_mul]
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs740.ConvexMeasureNs1124
