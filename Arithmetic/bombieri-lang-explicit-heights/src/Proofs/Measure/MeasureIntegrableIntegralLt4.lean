import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs2367.MeasureIntegrableNs20

open aux_sym_5167.AuxNs5459

variable {N : ℕ}

theorem aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem aux_lem_2878 : ContDiff ℝ 2 (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem of_complex_lem_698 {Y W : ℂ → AuxStruct22 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) : ContDiffAt ℝ 2 (fun t => star (Y t) ⬝ᵥ W t) z := by
  simp only [dotProduct]
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun t => Y t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hY
  have h2 : ContDiffAt ℝ 2 (fun t => W t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hW
  have h3 : ContDiffAt ℝ 2 (fun t => starRingEnd ℂ (Y t i)) z :=
    conjCLE.contDiff.contDiffAt.comp z h1
  exact h3.mul h2

theorem aux_lem_11275 {Y W : ℂ → AuxStruct22 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) (h0 : Y z ≠ 0) : ContDiffAt ℝ 2 (fun t => aux_decl_566 (Y t) (W t)) z := by
  unfold aux_decl_566
  have h_step_33477 : ContDiffAt ℝ 2 (fun t => aux_sym_1914 (Y t)) z := aux_lem_2878.contDiffAt.comp z hY
  have aux_sym_4620 : ContDiffAt ℝ 2 (fun t => aux_sym_1914 (W t)) z := aux_lem_2878.contDiffAt.comp z hW
  have hd : ContDiffAt ℝ 2 (fun t => ‖star (Y t) ⬝ᵥ W t‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (of_complex_lem_698 hY hW)
  exact ((h_step_33477.mul aux_sym_4620).sub hd).div (h_step_33477.pow 2) (pow_ne_zero 2 (aux_lt_lem_788 h0).ne')

theorem log_lem_14 {Y : ℂ → AuxStruct22 N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z) (h0 : Y z ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (aux_sym_1914 (Y t))) z :=
  (aux_lem_2878.contDiffAt.comp z hY).log (aux_lt_lem_788 h0).ne'

theorem complex_deriv_eq_lem_8 {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun t => (f t : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun t => (f t : ℂ)) = ofRealCLM ∘ f from rfl, h]
  simp

theorem complex_eq_of_deriv_lem {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    aux_sym_1609 (fun t => (f t : ℂ)) z 1 = starRingEnd ℂ (aux_sym_310 (fun t => (f t : ℂ)) z 1) := by
  simp only [aux_sym_1609, aux_sym_310, complex_deriv_eq_lem_8 hf, smul_eq_mul, mul_one, map_div₀, map_sub, map_mul,
    conj_ofReal, conj_I, map_ofNat]
  ring


theorem complex_eq_lem_205 {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    aux_sym_1609 (fun t => aux_sym_310 (fun s => (f s : ℂ)) t 1) z 1 = (aux_sym_3547 f z 1 : ℂ) := by
  have aux_sym_398 : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have heq : (fun t => aux_sym_310 (fun s => (f s : ℂ)) t 1) =ᶠ[𝓝 z]
      fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ)) := by
    filter_upwards [aux_sym_398] with t ht
    simp only [aux_sym_310, complex_deriv_eq_lem_8 ht, smul_eq_mul, mul_one]
    ring
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ w : ℂ, HasFDerivAt (fun t => ((fderiv ℝ f t w : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip w)) z :=
    fun w => ofRealCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const w z))
  have hB : HasFDerivAt (fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ))) _ z :=
    ((hA 1).sub ((hA I).const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsymm := (hf.isSymmSndFDerivAt (by simp)) 1 I
  simp only [aux_sym_1609, heq.fderiv_eq, hB.fderiv, aux_sym_3547]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, ofRealCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    zero_add, mul_one]
  rw [hsymm]
  push_cast
  linear_combination (-((fderiv ℝ (fderiv ℝ f) z I I : ℝ) : ℂ) / 4) * I_mul_I

theorem log_eq_lem_66 (hL : matrixComplexAnalyticDef_2) (hR : sum_aux_7) {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) : aux_sym_3547 (fun t => Real.log (aux_sym_1914 (X t))) z 1 = aux_decl_566 (X z) (deriv X z) := by
  have h2 : ContDiffAt ℝ 2 (fun y : AuxStruct22 N => Real.log (aux_sym_1914 y)) (X z) :=
    aux_lem_2878.contDiffAt.log (aux_lt_lem_788 h0).ne'
  have h := hL.2.1 ℂ (AuxStruct22 N) (fun y => Real.log (aux_sym_1914 y)) X z 1 h2 hX
  rw [show (fun t => Real.log (aux_sym_1914 (X t))) = (fun y : AuxStruct22 N => Real.log (aux_sym_1914 y)) ∘ X from rfl, h]
  exact ((hR N 0).2 (X z) h0).2 (fderiv ℂ X z 1) |>.1

theorem continuous_lem_82 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => aux_sym_310 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [aux_sym_310]
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem continuous_lem_215 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => aux_sym_1609 g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [aux_sym_1609]
  exact ((h.clm_apply continuousAt_const).add
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem aux_lem_15472 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun t => aux_sym_310 g t 1) z := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  simp only [aux_sym_310]
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2


theorem aux_sym_6697 (y : AuxStruct22 N) : 0 ≤ aux_sym_1914 y := Finset.sum_nonneg fun _ _ => by positivity

theorem le_of_complex_dist_lem_5 {X : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    aux_sym_1914 (X z) ≤ 1 := by
  set L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).symm
  have hn : ∀ t, ‖L (X t)‖ ^ 2 = aux_sym_1914 (X t) := fun t => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, aux_sym_1914]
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

theorem deriv_log_le_of_complex_lem {X : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (h_step_54353 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) (hS : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ fderiv ℝ (fun t => Real.log (aux_sym_1914 (X t))) z z := by
  have h_step_43403 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hmax : IsMaxOn (fun t => Real.log (aux_sym_1914 (X t))) (closedBall 0 1) z := by
    refine isMaxOn_iff.2 fun t ht => ?_
    rw [hS z hz, Real.log_one]
    exact Real.log_nonpos (aux_sym_6697 _) (le_of_complex_dist_lem_5 hX hS ht)
  have hdiff : DifferentiableAt ℝ (fun t => Real.log (aux_sym_1914 (X t))) z :=
    (log_lem_14 ((hX z h_step_43403).contDiffAt.restrict_scalars ℝ) (h_step_54353 z h_step_43403)).differentiableAt
      (by norm_num)
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall 0 1).segment_subset h_step_43403 (mem_closedBall_self zero_le_one)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at h
  linarith


theorem complex_deriv_eq_lem_22 (c : ℝ) {l : ℂ → ℝ} {z : ℂ} (hl : DifferentiableAt ℝ l z) :
    ((c : ℂ) * aux_sym_310 (fun t => (l t : ℂ)) z 1 * z).re = c * fderiv ℝ l z z / 2 := by
  have aux_sym_8385 : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  have hz : fderiv ℝ l z z = z.re * fderiv ℝ l z 1 + z.im * fderiv ℝ l z I := by
    rw [congrArg (fderiv ℝ l z) aux_sym_8385, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  simp only [aux_sym_310, complex_deriv_eq_lem_8 hl, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem integral_complex_le_lem_12 (hL : matrixComplexAnalyticDef_2) (hG : integralComplexDistDef) (hR : sum_aux_7)
    (X V : ℂ → AuxStruct22 N) (A : ℝ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_step_54353 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1 ∧ aux_decl_566 (X z) (V z) ≤ A) :
    ∫ z in ball (0 : ℂ) 1, 2 * (aux_sym_310 (fun t => (aux_decl_566 (X t) (V t) : ℂ)) z 1 *
        aux_sym_1609 (fun t => (Real.log (aux_sym_1914 (X t)) : ℂ)) z 1).re ≤
      2 * A * (∫ z in ball (0 : ℂ) 1, aux_decl_566 (X z) (deriv X z)) -
        2 * ∫ z in ball (0 : ℂ) 1, aux_decl_566 (X z) (V z) * aux_decl_566 (X z) (deriv X z) := by
  set F : ℂ → ℝ := fun t => aux_decl_566 (X t) (V t) with h_step_29193
  set l : ℂ → ℝ := fun t => Real.log (aux_sym_1914 (X t)) with h_step_249
  set e : ℂ → ℝ := fun t => aux_decl_566 (X t) (deriv X t) with h_step_43349
  set G : ℂ → ℂ := fun t => aux_sym_310 (fun s => (l s : ℂ)) t 1 with h_step_15761
  set R : ℂ → ℝ := fun t => (aux_sym_310 (fun s => (F s : ℂ)) t 1 * aux_sym_1609 (fun s => (l s : ℂ)) t 1).re
    with h_step_40938
  have h_step_55049 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z :=
    fun z hz => (hX z hz).contDiffAt.restrict_scalars ℝ
  have hVr : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 V z :=
    fun z hz => (hV z hz).contDiffAt.restrict_scalars ℝ
  have aux_sym_4641 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z :=
    fun z hz => aux_lem_11275 (h_step_55049 z hz) (hVr z hz) (h_step_54353 z hz)
  have aux_sym_7560 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 l z :=
    fun z hz => log_lem_14 (h_step_55049 z hz) (h_step_54353 z hz)
  have aux_sym_5187 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 e z :=
    fun z hz => aux_lem_11275 (h_step_55049 z hz) ((hX z hz).deriv.contDiffAt.restrict_scalars ℝ) (h_step_54353 z hz)
  have h_step_55601 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (F t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (aux_sym_4641 z hz)
  have h_step_41809 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (l t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (aux_sym_7560 z hz)
  have aux_sym_4939 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => aux_lem_15472 (h_step_41809 z hz)
  have hg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z :=
    fun z hz => (contDiffAt_const.sub ((h_step_55601 z hz).of_le (by norm_num))).mul (aux_sym_4939 z hz)
  have aux_sym_2202 : ∀ z ∈ closedBall (0 : ℂ) 1,
      (aux_sym_1609 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re = (A - F z) * e z - R z := by
    intro z hz
    have hu : HasFDerivAt (fun t => (A : ℂ) - (F t : ℂ)) (-(fderiv ℝ (fun t => (F t : ℂ)) z)) z :=
      ((h_step_55601 z hz).differentiableAt (by norm_num)).hasFDerivAt.const_sub (A : ℂ)
    have aux_sym_6589 : HasFDerivAt G (fderiv ℝ G z) z := ((aux_sym_4939 z hz).differentiableAt (by norm_num)).hasFDerivAt
    have aux_sym_4448 : aux_sym_1609 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1 =
        ((A : ℂ) - F z) * aux_sym_1609 G z 1 - G z * aux_sym_1609 (fun t => (F t : ℂ)) z 1 := by
      have hm : HasFDerivAt (fun t => ((A : ℂ) - (F t : ℂ)) * G t) _ z := hu.mul aux_sym_6589
      unfold aux_sym_1609
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have h_step_21305 : aux_sym_1609 G z 1 = (e z : ℂ) := by
      rw [h_step_15761, complex_eq_lem_205 (aux_sym_7560 z hz), log_eq_lem_66 hL hR (hX z hz) (h_step_54353 z hz)]
    have h_step_55963 := complex_eq_of_deriv_lem ((aux_sym_4641 z hz).differentiableAt (by norm_num))
    have h_step_42921 : G z = starRingEnd ℂ (aux_sym_1609 (fun t => (l t : ℂ)) z 1) := by
      rw [complex_eq_of_deriv_lem ((aux_sym_7560 z hz).differentiableAt (by norm_num)), Complex.conj_conj]
    rw [aux_sym_4448, h_step_21305, h_step_55963, h_step_42921, ← map_mul]
    simp only [h_step_40938, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  have hI : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) → IntegrableOn f (ball 0 1) :=
    fun f hf => (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have aux_sym_7728 : ContinuousOn e (closedBall 0 1) := fun z hz => (aux_sym_5187 z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz => (aux_sym_4641 z hz).continuousAt.continuousWithinAt
  have h_step_44942 : ContinuousOn R (closedBall 0 1) := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((continuous_lem_82 ((h_step_55601 z hz).of_le (by norm_num))).mul
      (continuous_lem_215 ((h_step_41809 z hz).of_le (by norm_num))))).continuousWithinAt
  have hS2 := hG.2 _ hg1
  have hci : CircleIntegrable (fun t => ((A : ℂ) - (F t : ℂ)) * G t * t) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (((hg1 z (sphere_subset_closedBall hz)).continuousAt).mul continuousAt_id).continuousWithinAt
  have hdc : ContinuousOn (fun z => aux_sym_1609 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (closedBall 0 1) :=
    fun z hz => (continuous_lem_215 (hg1 z hz)).continuousWithinAt
  have hdi : IntegrableOn (fun z => aux_sym_1609 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (ball 0 1) :=
    (hdc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have aux_sym_2555 : 0 ≤ ∫ z in ball (0 : ℂ) 1, (aux_sym_1609 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re := by
    have aux_sym_8919 := integral_re hdi
    simp only [RCLike.re_to_complex] at aux_sym_8919
    rw [aux_sym_8919, hS2, Complex.re_ofReal_mul]
    apply mul_nonneg Real.pi_pos.le
    rw [← Complex.reCLM_apply, ← reCLM.circleAverage_comp_comm hci]
    apply Real.circleAverage_nonneg_of_nonneg
    intro t ht
    rw [abs_one] at ht
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((A : ℂ) - (F t : ℂ)) = ((A - F t : ℝ) : ℂ) by push_cast; rfl]
    rw [complex_deriv_eq_lem_22 _ ((aux_sym_7560 t (sphere_subset_closedBall ht)).differentiableAt (by norm_num))]
    have h1 := deriv_log_le_of_complex_lem hX h_step_54353 (fun z hz => (hS z hz).1) ht
    have h2 := sub_nonneg.2 (hS t ht).2
    exact div_nonneg (mul_nonneg h2 h1) zero_le_two
  have h_step_54194 : ∫ z in ball (0 : ℂ) 1, (aux_sym_1609 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re =
      ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz => aux_sym_2202 z (ball_subset_closedBall hz)
  have hsplit : ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) =
      A * (∫ z in ball (0 : ℂ) 1, e z) - (∫ z in ball (0 : ℂ) 1, F z * e z) -
        ∫ z in ball (0 : ℂ) 1, R z := by
    have h_step_10671 : ContinuousOn (fun z => (A - F z) * e z) (closedBall 0 1) :=
      (continuousOn_const.sub hFc).mul aux_sym_7728
    rw [integral_sub (hI _ h_step_10671) (hI _ h_step_44942)]
    have h_step_55675 : (fun z => (A - F z) * e z) = fun z => A * e z - F z * e z := by
      funext z
      ring
    rw [h_step_55675, integral_sub (hI (fun z => A * e z) (continuousOn_const.mul aux_sym_7728))
      (hI (fun z => F z * e z) (hFc.mul aux_sym_7728)), integral_const_mul]
  show ∫ z in ball (0 : ℂ) 1, 2 * R z ≤ 2 * A * (∫ z in ball (0 : ℂ) 1, e z) -
    2 * ∫ z in ball (0 : ℂ) 1, F z * e z
  rw [integral_const_mul]
  linarith

end aux_sym_5167.AuxNs5459.AuxNs2367.MeasureIntegrableNs20
