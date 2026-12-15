import Proofs.ConvexMeasure.ConvexMeasureNs102ConvexMeasureSupp
import Proofs.ConvexMeasure.ConvexMeasureNs2064ConvexMeasure306

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs812

open ConvexMeasureNs102 ConvexMeasureNs2064

variable {n : ℕ}

private lemma cont_prop_of_compact_lem {E : Type*} [NormedAddCommGroup E] {Ω K : Set (Space2 n)}
    {f : Space2 n → E} (h_step_hyp_61992 : IsOpen Ω) (hK : IsCompact K) (h_subset_hyp_24 : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (h0 : ∀ y ∉ K, f y = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.continuousAt (h_step_hyp_61992.mem_nhds hy)
  · have h_step_hyp_17542 : y ∉ K := fun h => hy (h_subset_hyp_24 h)
    have : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h_step_hyp_17542] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

private lemma convex_measure_prop_of_cont_compact_lem {E : Type*} [NormedAddCommGroup E] {Ω K : Set (Space2 n)}
    {f : Space2 n → E} (p : ENNReal) (h_step_hyp_61992 : IsOpen Ω) (hK : IsCompact K) (h_subset_hyp_24 : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ y ∉ K, f y = 0) : MemLp f p volume :=
  (cont_prop_of_compact_lem h_step_hyp_61992 hK h_subset_hyp_24 hf h0).memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

private lemma cont_eq_lem_236 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g : Space2 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space2 n) : ContinuousOn (fun y => derivDef_32 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen h_step_hyp_61992 (by simp)
  unfold derivDef_32
  fun_prop

private lemma cont_eq_lem_366 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {g : Space2 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : Space2 n) : ContinuousOn (fun y => derivDef_8 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen h_step_hyp_61992 (by simp)
  unfold derivDef_8
  fun_prop


private lemma convex_measure_eq_zero_of_supp_lem_8 {θ : Space2 n → ℂ} (y : Space2 n) (hy : y ∉ tsupport θ) (v : Space2 n) :
    derivDef_32 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [derivDef_32, this]

private lemma convex_measure_eq_zero_of_supp_lem_10 {θ : Space2 n → ℂ} (y : Space2 n) (hy : y ∉ tsupport θ) (v : Space2 n) :
    derivDef_8 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [derivDef_8, this]

private lemma exp_norm_eq_lem_38 (x : ℝ) (z : ℂ) :
    ‖(Real.exp (x / 2) : ℂ) * z‖ ^ 2 = Real.exp x * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma exp_eq_lem_104 (x : ℝ) :
    (Real.exp (x / 2) : ℂ) * (Real.exp (-x / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]

private lemma exp_eq_lem_50 (x : ℝ) :
    (Real.exp (-x / 2) : ℂ) * (Real.exp (x / 2) : ℂ) = 1 := by
  rw [mul_comm, exp_eq_lem_104]

private lemma convex_measure_prop_of_euclid_measurable_lem {μ : Measure (Space2 n)} {f : Space2 n → EuclideanSpace ℂ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h⟩

private lemma euclid_norm_integral_lt_lem {μ : Measure (Space2 n)} (X : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    ∫⁻ y, ENNReal.ofReal (‖(X : Space2 n → EuclideanSpace ℂ (Fin n)) y‖ ^ 2) ∂μ < ⊤ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).1 (Lp.memLp X)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 h.2

private lemma convex_measure_eq_lem_5888 (g : Space2 n → ℂ) (y u v : Space2 n) : derivDef_32 g y (u + v) = derivDef_32 g y u + derivDef_32 g y v := by
  simp only [derivDef_32, smul_add, map_add]
  ring

private lemma convex_measure_eq_lem_6874 (g : Space2 n → ℂ) (y : Space2 n) (c : ℂ) (v : Space2 n) :
    derivDef_32 g y (c • v) = conj c * derivDef_32 g y v := by
  have key : ∀ w : Space2 n, c • w = c.re • w + c.im • (I • w) := by
    intro w
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hI : I • (c • v) = c.re • (I • v) - c.im • v := by
    rw [smul_comm, key (I • v), smul_smul, I_mul_I, neg_one_smul]
    simp only [smul_neg]
    abel
  simp only [derivDef_32]
  rw [hI, key v]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  rw [show conj c = (c.re : ℂ) - c.im * I from by apply Complex.ext <;> simp]
  ring_nf
  rw [I_sq]
  ring

private lemma convex_measure_eq_zero_lem_630 (g : Space2 n → ℂ) (y : Space2 n) : derivDef_32 g y 0 = 0 := by
  simp [derivDef_32]

private lemma sum_eq_lem_1526 (g : Space2 n → ℂ) (y v : Space2 n) :
    derivDef_32 g y v = ∑ i, conj (v i) * derivDef_32 g y (convexMeasureDef_898 i) := by
  have core_arithmetic_eq_lem_15176 : v = ∑ i, v i • convexMeasureDef_898 i := by
    ext j
    simp [convexMeasureDef_898, Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ s : Finset (Fin n), derivDef_32 g y (∑ i ∈ s, v i • convexMeasureDef_898 i) = ∑ i ∈ s, conj (v i) * derivDef_32 g y (convexMeasureDef_898 i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [convex_measure_eq_zero_lem_630]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, convex_measure_eq_lem_5888, convex_measure_eq_lem_6874, ih]
  conv_lhs => rw [core_arithmetic_eq_lem_15176]
  exact hsum _

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_lem_1204 (hW : IsNormSumIntegralEqZeroPred) {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω)
    {g : Space2 n → ℂ} {F φ₀ φ ψ : Space2 n → ℝ} (hD : CoreArithmeticNs2390 Ω g F φ₀) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_le_hyp_790 : ∀ y ∈ Ω, ∀ v, derivDef_60 φ₀ y v + 2 * matrixNormSumDef (fun j => derivDef_8 (fun z => (ψ z : ℂ)) y (convexMeasureDef_898 j)) * matrixNormSumDef v ≤
      derivDef_60 φ y v)
    (η : ℕ → Space2 n → ℝ) (b : ℝ) (hη : ∀ k, IsSuppSubsetPred4 Ω fun z => (η k z : ℂ))
    (h_mem_hyp_1806 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_deg_mem_hyp_2 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (hf : mass_2 Ω (fun y => matrixNormSumDef fun j => derivDef_32 g y (convexMeasureDef_898 j)) (φ - ψ) < ⊤)
    (hM : mass_2 Ω F (φ - 2 • ψ) < ⊤) (θ : Fin n → Space2 n → ℂ) (hθ : ∀ j, IsSuppSubsetPred4 Ω (θ j)) :
    ‖∑ j, ∫ y, derivDef_32 g y (convexMeasureDef_898 j) * θ j y‖ ^ 2 ≤ 2 * (mass_2 Ω F (φ - 2 • ψ)).toReal *
      ∫ y in Ω, ‖∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
  classical
  have h_measurable_hyp_74 : MeasurableSet Ω := h_step_hyp_61992.measurableSet
  obtain ⟨hgs, h_step_hyp_53194, hFc, h_finite_hyp_38⟩ := hD
  set w₂ : Space2 n → ℝ := fun y => φ y - ψ y with h_step_hyp_39668
  have hw₂ : ContinuousOn w₂ Ω := hφ.continuousOn.sub hψ.continuousOn
  set K : Set (Space2 n) := ⋃ j, tsupport (θ j) with h_step_hyp_26958
  have hK : IsCompact K := isCompact_iUnion fun j => (hθ j).2.1
  have h_subset_hyp_24 : K ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  let vec : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  set integralDef_28 : Space2 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * derivDef_32 g y (convexMeasureDef_898 i) with h_step_hyp_42290
  have h_cont_hyp_120 : ContinuousOn integralDef_28 Ω := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul (cont_eq_lem_236 h_step_hyp_61992 hgs _)
  have hfv : MemLp integralDef_28 2 (volume.restrict Ω) := by
    refine convex_measure_prop_of_euclid_measurable_lem (h_cont_hyp_120.aestronglyMeasurable h_measurable_hyp_74) ?_
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_measurable_hyp_74 fun y _ => ?_) hf
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold matrixNormSumDef
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_step_hyp_42290, vec, PiLp.toLp_apply, Pi.sub_apply]
    rw [exp_norm_eq_lem_38, mul_comm]
  set ComplexAnalyticNs88 : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hfv.toLp integralDef_28 with h_step_hyp_3132
  set IsIntegralExistsPred : Space2 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => -((Real.exp (w₂ y / 2) : ℂ) * conj (θ i y)) with h_step_hyp_18356
  have hav : MemLp IsIntegralExistsPred 2 (volume.restrict Ω) := by
    refine (convex_measure_prop_of_cont_compact_lem 2 h_step_hyp_61992 hK h_subset_hyp_24 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul
        (Complex.continuous_conj.comp (hθ i).1.continuous).continuousOn).neg
    · intro y hy
      have : ∀ i, θ i y = 0 := fun i => image_eq_zero_of_notMem_tsupport
        (fun h => hy (mem_iUnion.2 ⟨i, h⟩))
      ext i
      simp [h_step_hyp_18356, vec, this]
  set A : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hav.toLp IsIntegralExistsPred with h_step_hyp_60346
  set val_iff_lem_160 : {ϑ : Space2 n → ℂ // IsSuppSubsetPred4 Ω ϑ} × Fin n × Fin n → Space2 n → EuclideanSpace ℂ (Fin n) :=
    fun p y => vec fun i => (Real.exp (w₂ y / 2) : ℂ) *
      ((if i = p.2.2 then conj (derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.1)) else 0) -
        (if i = p.2.1 then conj (derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.2)) else 0)) with h_step_hyp_37712
  have h_step_hyp_42908 : ∀ p, MemLp (val_iff_lem_160 p) 2 (volume.restrict Ω) := by
    intro p
    refine (convex_measure_prop_of_cont_compact_lem 2 h_step_hyp_61992 p.1.2.2.1 p.1.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      have h1 := (cont_eq_lem_236 isOpen_univ p.1.2.1.contDiffOn (convexMeasureDef_898 p.2.1)).mono (subset_univ Ω)
      have h2 := (cont_eq_lem_236 isOpen_univ p.1.2.1.contDiffOn (convexMeasureDef_898 p.2.2)).mono (subset_univ Ω)
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul ?_
      split_ifs
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub continuousOn_const
      · exact continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact continuousOn_const.sub continuousOn_const
    · intro y hy
      ext i
      simp [h_step_hyp_37712, vec, convex_measure_eq_zero_of_supp_lem_8 y hy]
  set D : {ϑ : Space2 n → ℂ // IsSuppSubsetPred4 Ω ϑ} × Fin n × Fin n → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun p => (h_step_hyp_42908 p).toLp (val_iff_lem_160 p) with h_step_hyp_8568
  set Z : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range D))ᗮ with h_step_hyp_32496
  have h_step_hyp_47952 : ∀ X, (∀ p, ⟪D p, X⟫_ℂ = 0) → X ∈ Z := by
    intro X hX
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hX p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h_step_hyp_14558 : ∀ p X, ⟪D p, X⟫_ℂ = ∫ y in Ω, (Real.exp (w₂ y / 2) : ℂ) *
      (derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.1) * (X : Space2 n → EuclideanSpace ℂ (Fin n)) y p.2.2 -
        derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.2) * (X : Space2 n → EuclideanSpace ℂ (Fin n)) y p.2.1) := by
    intro p X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h_step_hyp_42908 p).coeFn_toLp] with y hy
    simp only [h_step_hyp_8568]
    rw [hy, PiLp.inner_apply]
    simp only [h_step_hyp_37712, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, map_sub, Complex.conj_ofReal,
      apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set bv : {ϑ : Space2 n → ℂ // IsSuppSubsetPred4 Ω ϑ} → Space2 n → EuclideanSpace ℂ (Fin n) :=
    fun ϑ y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * conj (derivDef_8 ϑ.1 y (convexMeasureDef_898 i)) with h_step_hyp_9552
  have hbv : ∀ ϑ, MemLp (bv ϑ) 2 (volume.restrict Ω) := by
    intro ϑ
    refine (convex_measure_prop_of_cont_compact_lem 2 h_step_hyp_61992 ϑ.2.2.1 ϑ.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul
        (Complex.continuous_conj.comp_continuousOn
          ((cont_eq_lem_366 isOpen_univ ϑ.2.1.contDiffOn _).mono (subset_univ Ω)))
    · intro y hy
      ext i
      simp [h_step_hyp_9552, vec, convex_measure_eq_zero_of_supp_lem_10 y hy]
  set B : {ϑ : Space2 n → ℂ // IsSuppSubsetPred4 Ω ϑ} → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun ϑ => (hbv ϑ).toLp (bv ϑ) with h_step_hyp_21066
  have h_mem_hyp_450 : ComplexAnalyticNs88 ∈ Z := by
    refine h_step_hyp_47952 ComplexAnalyticNs88 fun p => ?_
    rw [h_step_hyp_14558]
    have val_fld_2606 := p.1.2
    calc _ = ∫ y in Ω, (derivDef_32 g y (convexMeasureDef_898 p.2.2) * derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.1) -
          derivDef_32 g y (convexMeasureDef_898 p.2.1) * derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hfv.coeFn_toLp] with y hy
          simp only [h_step_hyp_3132]
          rw [hy]
          simp only [h_step_hyp_42290, vec, PiLp.toLp_apply]
          linear_combination (derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.1) * derivDef_32 g y (convexMeasureDef_898 p.2.2) -
            derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.2) * derivDef_32 g y (convexMeasureDef_898 p.2.1)) * exp_eq_lem_104 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_eq_zero_lem_24 h_step_hyp_61992 hgs val_fld_2606 _ _
          · intro y hy
            rw [convex_measure_eq_zero_of_supp_lem_8 y (fun h => hy (val_fld_2606.2.2 h)), convex_measure_eq_zero_of_supp_lem_8 y (fun h => hy (val_fld_2606.2.2 h))]
            ring
  have hc : ∀ (ϑ : {ϑ : Space2 n → ℂ // IsSuppSubsetPred4 Ω ϑ}) y v,
      conj (derivDef_8 ϑ.1 y v) = derivDef_32 (fun z => conj (ϑ.1 z)) y v := by
    intro ϑ y v
    have := convex_measure_eq_of_diff_lem_26 (θ := fun z => conj (ϑ.1 z)) (y := y)
      ((convex_measure_eq_lem_896 ϑ.2).1.differentiable (by simp) y) v
    simp only [Complex.conj_conj] at this
    rw [this, Complex.conj_conj]
  have h_step_hyp_11636 : ∀ ϑ, B ϑ ∈ Z := by
    intro ϑ
    refine h_step_hyp_47952 (B ϑ) fun p => ?_
    rw [h_step_hyp_14558]
    calc _ = ∫ y in Ω, (derivDef_32 (fun z => conj (ϑ.1 z)) y (convexMeasureDef_898 p.2.2) * derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.1) -
          derivDef_32 (fun z => conj (ϑ.1 z)) y (convexMeasureDef_898 p.2.1) * derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hbv ϑ).coeFn_toLp] with y hy
          simp only [h_step_hyp_21066]
          rw [hy]
          simp only [h_step_hyp_9552, vec, PiLp.toLp_apply]
          rw [← hc, ← hc]
          linear_combination (derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.1) * conj (derivDef_8 ϑ.1 y (convexMeasureDef_898 p.2.2)) -
            derivDef_32 p.1.1 y (convexMeasureDef_898 p.2.2) * conj (derivDef_8 ϑ.1 y (convexMeasureDef_898 p.2.1))) * exp_eq_lem_104 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_eq_zero_lem_24 h_step_hyp_61992 (convex_measure_eq_lem_896 ϑ.2).1.contDiffOn p.1.2 _ _
          · intro y hy
            rw [convex_measure_eq_zero_of_supp_lem_8 y (fun h => hy (p.1.2.2.2 h)), convex_measure_eq_zero_of_supp_lem_8 y (fun h => hy (p.1.2.2.2 h))]
            ring
  set A' := Z.starProjection A with h_step_hyp_33168
  have h_mem_hyp_1496 : A' ∈ Z := Z.starProjection_apply_mem A
  have h_step_hyp_36826 : A - A' ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal A
  have hA1 : ⟪ComplexAnalyticNs88, A⟫_ℂ = ⟪ComplexAnalyticNs88, A'⟫_ℂ := by
    have := Z.inner_right_of_mem_orthogonal h_mem_hyp_450 h_step_hyp_36826
    rwa [inner_sub_right, sub_eq_zero] at this
  have hA2 : ∀ ϑ, ⟪B ϑ, A⟫_ℂ = ⟪B ϑ, A'⟫_ℂ := fun ϑ => by
    have := Z.inner_right_of_mem_orthogonal (h_step_hyp_11636 ϑ) h_step_hyp_36826
    rwa [inner_sub_right, sub_eq_zero] at this
  set α' : Space2 n → Space2 n :=
    fun y i => (Real.exp (w₂ y / 2) : ℂ) * (A' : Space2 n → EuclideanSpace ℂ (Fin n)) y i with h_step_hyp_39390
  set t : Space2 n → ℂ := fun y => (Real.exp (φ y - 2 * ψ y) : ℂ) * ∑ j, conj (derivDef_32 (θ j) y (convexMeasureDef_898 j))
    with h_step_hyp_45322
  have hα : AEStronglyMeasurable α' (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun y => (Real.exp (w₂ y / 2) : ℂ)) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).aestronglyMeasurable h_measurable_hyp_74
    have h2 : AEStronglyMeasurable (fun y => WithLp.ofLp ((A' : Space2 n → EuclideanSpace ℂ (Fin n)) y))
        (volume.restrict Ω) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable A')
    exact h1.smul h2
  have h_step_hyp_9590 : mass_2 Ω (fun y => matrixNormSumDef (α' y)) (φ - ψ) < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_measurable_hyp_74 fun y _ => ?_) (euclid_norm_integral_lt_lem A')
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold matrixNormSumDef
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_step_hyp_39390, Pi.sub_apply]
    rw [exp_norm_eq_lem_38, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp [h_step_hyp_39668]
  have h_le_hyp_10174 : ∀ j, ContinuousOn (fun y => derivDef_32 (θ j) y (convexMeasureDef_898 j)) Ω := fun j =>
    (cont_eq_lem_236 isOpen_univ (hθ j).1.contDiffOn _).mono (subset_univ _)
  have hφ₁ : ContinuousOn (fun y => φ y - 2 * ψ y) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have ht : AEStronglyMeasurable t (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ h_measurable_hyp_74
    exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ₁)).mul
      (continuousOn_finsetSum _ fun j _ => Complex.continuous_conj.comp_continuousOn (h_le_hyp_10174 j))
  set R : ℝ := ∫ y in Ω, ‖∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) with h_eq_hyp_7114
  have h_integrable_hyp_56 : IntegrableOn (fun y => ‖∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y)) Ω := by
    refine (memLp_one_iff_integrable.1 (convex_measure_prop_of_cont_compact_lem 1 h_step_hyp_61992 hK h_subset_hyp_24 ?_ ?_)).integrableOn
    · exact ((continuous_norm.comp_continuousOn (continuousOn_finsetSum _ fun j _ => h_le_hyp_10174 j)).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₁)
    · intro y hy
      have : ∀ j, derivDef_32 (θ j) y (convexMeasureDef_898 j) = 0 := fun j =>
        convex_measure_eq_zero_of_supp_lem_8 y (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _
      simp [this]
  have h_norm_le_hyp_128 : mass_2 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal R := by
    rw [h_eq_hyp_7114, ofReal_integral_eq_lintegral_ofReal h_integrable_hyp_56 (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun h_measurable_hyp_74 fun y _ => ?_
    congr 1
    simp only [h_step_hyp_45322]
    rw [← map_sum, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have e : Real.exp (φ y - 2 * ψ y) ^ 2 * Real.exp (-(φ y - 2 * ψ y)) = Real.exp (φ y - 2 * ψ y) := by
      rw [sq, mul_assoc, ← Real.exp_add]
      simp
    linear_combination (‖∑ j, derivDef_32 (θ j) y (convexMeasureDef_898 j)‖ ^ 2) * e
  have hT : ∀ ϑ, IsSuppSubsetPred4 Ω ϑ → ∫ y in Ω, (∑ j, α' y j * derivDef_8 ϑ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
    intro ϑ val_fld_2606
    have ha : ∫ y in Ω, (∑ j, α' y j * derivDef_8 ϑ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ⟪B ⟨ϑ, val_fld_2606⟩, A'⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, val_fld_2606⟩).coeFn_toLp] with y hy
      simp only [h_step_hyp_21066]
      rw [hy, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_step_hyp_9552, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, h_step_hyp_39390]
      have e1 : w₂ y / 2 + -(φ y - ψ y) = -(w₂ y) / 2 := by simp only [h_step_hyp_39668]; ring
      have e : (Real.exp (w₂ y / 2) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = (Real.exp (-(w₂ y) / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, e1]
      linear_combination ((A' : Space2 n → EuclideanSpace ℂ (Fin n)) y i * derivDef_8 ϑ y (convexMeasureDef_898 i)) * e
    have hc' : ⟪B ⟨ϑ, val_fld_2606⟩, A⟫_ℂ = ∫ y in Ω, -∑ i, conj (θ i y) * derivDef_8 ϑ y (convexMeasureDef_898 i) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, val_fld_2606⟩).coeFn_toLp, hav.coeFn_toLp] with y hy hy'
      simp only [h_step_hyp_21066, h_step_hyp_60346]
      rw [hy, hy', PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_step_hyp_9552, h_step_hyp_18356, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      linear_combination (-(conj (θ i y)) * derivDef_8 ϑ y (convexMeasureDef_898 i)) * exp_eq_lem_50 (w₂ y)
    have h_integrable_hyp_90 : ∀ i, Integrable (fun y => conj (θ i y) * derivDef_8 ϑ y (convexMeasureDef_898 i)) := fun i => by
      refine memLp_one_iff_integrable.1 (convex_measure_prop_of_cont_compact_lem 1 h_step_hyp_61992 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp (hθ i).1.continuous).mul
          (continuousOn_univ.1 (cont_eq_lem_366 isOpen_univ val_fld_2606.1.contDiffOn _))).continuousOn
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have h_integrable_hyp_38 : ∀ i, Integrable (fun y => conj (derivDef_32 (θ i) y (convexMeasureDef_898 i)) * ϑ y) := fun i => by
      refine memLp_one_iff_integrable.1 (convex_measure_prop_of_cont_compact_lem 1 h_step_hyp_61992 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp
          (continuousOn_univ.1 (cont_eq_lem_236 isOpen_univ (hθ i).1.contDiffOn _))).mul
          val_fld_2606.1.continuous).continuousOn
      · intro y hy
        simp [convex_measure_eq_zero_of_supp_lem_8 y hy]
    have h_integral_hyp_12 : ∀ i, ∫ y, conj (θ i y) * derivDef_8 ϑ y (convexMeasureDef_898 i) = -∫ y, conj (derivDef_32 (θ i) y (convexMeasureDef_898 i)) * ϑ y :=
      fun i => by
        rw [integral_eq_lem_336 h_step_hyp_61992 ((convex_measure_eq_lem_896 (hθ i)).1.of_le (by simp)).contDiffOn val_fld_2606 (convexMeasureDef_898 i)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [convex_measure_eq_of_diff_lem_26 ((hθ i).1.differentiable (by simp) y)]
    calc _ = ⟪B ⟨ϑ, val_fld_2606⟩, A'⟫_ℂ := ha
      _ = ⟪B ⟨ϑ, val_fld_2606⟩, A⟫_ℂ := (hA2 _).symm
      _ = ∫ y in Ω, -∑ i, conj (θ i y) * derivDef_8 ϑ y (convexMeasureDef_898 i) := hc'
      _ = ∫ y, -∑ i, conj (θ i y) * derivDef_8 ϑ y (convexMeasureDef_898 i) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have : ∀ i, θ i y = 0 := fun i =>
            image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
          simp [this]
      _ = ∑ i, ∫ y, conj (derivDef_32 (θ i) y (convexMeasureDef_898 i)) * ϑ y := by
          rw [integral_neg, integral_finsetSum _ fun i _ => h_integrable_hyp_90 i]
          simp only [h_integral_hyp_12, Finset.sum_neg_distrib, neg_neg]
      _ = ∫ y, ∑ i, conj (derivDef_32 (θ i) y (convexMeasureDef_898 i)) * ϑ y :=
          (integral_finsetSum _ fun i _ => h_integrable_hyp_38 i).symm
      _ = ∫ y in Ω, ∑ i, conj (derivDef_32 (θ i) y (convexMeasureDef_898 i)) * ϑ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport (fun h => hy (val_fld_2606.2.2 h))]
      _ = _ := by
          refine setIntegral_congr_fun h_measurable_hyp_74 fun y _ => ?_
          simp only [h_step_hyp_45322]
          have e : (Real.exp (φ y - 2 * ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            simp
          rw [← Finset.sum_mul]
          linear_combination (-((∑ i, conj (derivDef_32 (θ i) y (convexMeasureDef_898 i))) * ϑ y)) * e
  have hS : ∀ ϑ, IsSuppSubsetPred4 Ω ϑ → ∀ j k, ∫ y in Ω, (α' y k * derivDef_32 ϑ y (convexMeasureDef_898 j) - α' y j * derivDef_32 ϑ y (convexMeasureDef_898 k)) = 0 := by
    intro ϑ val_fld_2606 j k
    have h0 : ⟪D (⟨ϑ, val_fld_2606⟩, j, k), A'⟫_ℂ = 0 :=
      (Submodule.span ℂ (Set.range D)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨(⟨ϑ, val_fld_2606⟩, j, k), rfl⟩) h_mem_hyp_1496
    rw [h_step_hyp_14558] at h0
    rw [← h0]
    congr 1
    ext y
    simp only [h_step_hyp_39390]
    ring
  have hL := convex_measure_prop_lem_306 hW h_step_hyp_61992 h_step_hyp_53194 (fun y hy v => (h_finite_hyp_38 y hy).2 v |>.1) hφ hψ h_le_hyp_790 η b hη h_mem_hyp_1806 h_deg_mem_hyp_2 α' t
    hα ht h_step_hyp_9590 (h_norm_le_hyp_128 ▸ ENNReal.ofReal_lt_top) hT hS
  have h_integrable_hyp_142 : ∀ i, Integrable (fun y => derivDef_32 g y (convexMeasureDef_898 i) * θ i y) := fun i => by
    refine memLp_one_iff_integrable.1 (convex_measure_prop_of_cont_compact_lem 1 h_step_hyp_61992 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
    · exact (cont_eq_lem_236 h_step_hyp_61992 hgs _).mul (hθ i).1.continuous.continuousOn
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have h_step_hyp_7288 : ‖∑ j, ∫ y, derivDef_32 g y (convexMeasureDef_898 j) * θ j y‖ = ‖⟪ComplexAnalyticNs88, A⟫_ℂ‖ := by
    have h : ⟪ComplexAnalyticNs88, A⟫_ℂ = -conj (∑ j, ∫ y, derivDef_32 g y (convexMeasureDef_898 j) * θ j y) := by
      calc ⟪ComplexAnalyticNs88, A⟫_ℂ = ∫ y in Ω, -conj (∑ j, derivDef_32 g y (convexMeasureDef_898 j) * θ j y) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hfv.coeFn_toLp, hav.coeFn_toLp] with y hy hy'
            simp only [h_step_hyp_3132, h_step_hyp_60346]
            rw [hy, hy', PiLp.inner_apply, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [h_step_hyp_42290, h_step_hyp_18356, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
              Complex.conj_ofReal]
            linear_combination (-(conj (derivDef_32 g y (convexMeasureDef_898 i)) * conj (θ i y))) *
              exp_eq_lem_50 (w₂ y)
        _ = ∫ y, -conj (∑ j, derivDef_32 g y (convexMeasureDef_898 j) * θ j y) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
            have : ∀ i, θ i y = 0 := fun i =>
              image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
            simp [this]
        _ = _ := by rw [integral_neg, integral_conj, integral_finsetSum _ fun i _ => h_integrable_hyp_142 i]
    rw [h, norm_neg, Complex.norm_conj]
  have val_fld_3424 : ‖⟪ComplexAnalyticNs88, A'⟫_ℂ‖ₑ ^ 2 ≤ mass_2 Ω F (φ - 2 • ψ) *
      ∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (α' y) * Real.exp (-φ y)) := by
    set a : Space2 n → ℝ := fun y => F y * Real.exp (-(φ y - 2 * ψ y)) with h_step_hyp_44200
    set c : Space2 n → ℝ := fun y => derivDef_60 φ₀ y (α' y) * Real.exp (-φ y) with h_step_hyp_53444
    have matrix_linear_exists_lem_288 : ∀ᵐ y ∂(volume.restrict Ω), ‖⟪(ComplexAnalyticNs88 : Space2 n → EuclideanSpace ℂ (Fin n)) y,
        (A' : Space2 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (a y)) * ENNReal.ofReal (Real.sqrt (c y)) := by
      filter_upwards [hfv.coeFn_toLp, ae_restrict_mem h_measurable_hyp_74] with y hy h_mem_hyp_2760
      simp only [h_step_hyp_3132]
      rw [hy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_step_hyp_11614 : ∀ i, (A' : Space2 n → EuclideanSpace ℂ (Fin n)) y i =
          (Real.exp (-(w₂ y) / 2) : ℂ) * α' y i := by
        intro i
        simp only [h_step_hyp_39390]
        rw [← mul_assoc, exp_eq_lem_50, one_mul]
      have hinner : ⟪integralDef_28 y, (A' : Space2 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ =
          (Real.exp (-(w₂ y)) : ℂ) * conj (derivDef_32 g y (α' y)) := by
        rw [PiLp.inner_apply, sum_eq_lem_1526, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_step_hyp_42290, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          Complex.conj_conj, h_step_hyp_11614]
        have e : (Real.exp (-(w₂ y) / 2) : ℂ) * (Real.exp (-(w₂ y) / 2) : ℂ) = (Real.exp (-(w₂ y)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (conj (derivDef_32 g y (convexMeasureDef_898 i)) * α' y i) * e
      rw [hinner, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      obtain ⟨hF0, h_step_hyp_17402⟩ := h_finite_hyp_38 y h_mem_hyp_2760
      obtain ⟨h_ne_zero_hyp_608, hdb⟩ := h_step_hyp_17402 (α' y)
      have h1 : ‖derivDef_32 g y (α' y)‖ ≤ Real.sqrt (F y * derivDef_60 φ₀ y (α' y)) := Real.le_sqrt_of_sq_le hdb
      have hex : Real.exp (-(φ y - 2 * ψ y)) * Real.exp (-φ y) = Real.exp (-(w₂ y)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [h_step_hyp_39668]
        ring
      have hac : a y * c y = (F y * derivDef_60 φ₀ y (α' y)) * Real.exp (-(w₂ y)) ^ 2 := by
        simp only [h_step_hyp_44200, h_step_hyp_53444]
        linear_combination (F y * derivDef_60 φ₀ y (α' y)) * hex
      rw [← Real.sqrt_mul (mul_nonneg hF0 (Real.exp_pos _).le), hac,
        Real.sqrt_mul (mul_nonneg hF0 h_ne_zero_hyp_608), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have matrix_linear_eq_lem_5150 : ∀ u : Space2 n → ℝ, ContinuousOn u Ω →
        AEStronglyMeasurable (fun y => Real.exp (u y)) (volume.restrict Ω) := fun u hu =>
      (Real.continuous_exp.comp_continuousOn hu).aestronglyMeasurable h_measurable_hyp_74
    have matrix_linear_mem_lem_2736 : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (a y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hFc.aestronglyMeasurable h_measurable_hyp_74).mul (matrix_linear_eq_lem_5150 _ hφ₁.neg)).aemeasurable)
    have hL2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ₀) y) Ω :=
      (h_step_hyp_53194.fderiv_of_isOpen h_step_hyp_61992 (m := 1) (by simp)).continuousOn_fderiv_of_isOpen h_step_hyp_61992 le_rfl
    have hlm : AEStronglyMeasurable (fun y => derivDef_60 φ₀ y (α' y)) (volume.restrict Ω) := by
      have h_step_hyp_18170 := (hL2.aestronglyMeasurable h_measurable_hyp_74).prodMk hα
      have hcont : Continuous (fun p : (Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) × Space2 n =>
          (p.1 p.2 p.2 + p.1 (I • p.2) (I • p.2)) / 4) := by fun_prop
      refine (hcont.comp_aestronglyMeasurable h_step_hyp_18170).congr (ae_of_all _ fun y => ?_)
      simp only [derivDef_60]
    have matrix_eq_lem_588 : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (c y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hlm.mul (matrix_linear_eq_lem_5150 _ hφ.continuousOn.neg)).aemeasurable)
    have hsq : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) = ENNReal.ofReal x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt hx]
      · rw [Real.sqrt_eq_zero'.2 hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two matrix_linear_mem_lem_2736 matrix_eq_lem_588
    simp only [Pi.mul_apply, hsq] at hH
    have h_eq_hyp_6100 : ‖⟪ComplexAnalyticNs88, A'⟫_ℂ‖ₑ ≤ (mass_2 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ)) := by
      rw [L2.inner_def]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae matrix_linear_exists_lem_288).trans ?_)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun y => ?_
      simp [h_step_hyp_44200, nsmul_eq_mul]
    calc ‖⟪ComplexAnalyticNs88, A'⟫_ℂ‖ₑ ^ 2 ≤ ((mass_2 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left' h_eq_hyp_6100 2
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have h_step_hyp_14068 : 0 ≤ R := setIntegral_nonneg h_measurable_hyp_74 fun y _ => by positivity
  have h_card_le_hyp_212 : ENNReal.ofReal (‖⟪ComplexAnalyticNs88, A'⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (mass_2 Ω F (φ - 2 • ψ)).toReal * R) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine val_fld_3424.trans ?_
    calc mass_2 Ω F (φ - 2 • ψ) * ∫⁻ y in Ω, ENNReal.ofReal (derivDef_60 φ₀ y (α' y) * Real.exp (-φ y))
        ≤ mass_2 Ω F (φ - 2 • ψ) * (2 * ENNReal.ofReal R) := by
          rw [← h_norm_le_hyp_128]
          gcongr
      _ = ENNReal.ofReal (2 * (mass_2 Ω F (φ - 2 • ψ)).toReal * R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_ofNat]
          ring
  rw [h_step_hyp_7288, hA1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_card_le_hyp_212

end Arithmetic2.Hyperbolic.ConvexMeasureNs812
