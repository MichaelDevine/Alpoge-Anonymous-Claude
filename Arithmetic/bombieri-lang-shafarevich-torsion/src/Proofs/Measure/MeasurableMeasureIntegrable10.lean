import Proofs.Measure.MeasureIntegrableIntegral36
import Proofs.Measure.MeasurableMeasureIntegrableLe9

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace aux_sym_5167.AuxNs5459.MeasurableMeasureNs43

open MeasureIntegrableNs2 MeasurableMeasureNs116

variable {n : ℕ}

private lemma continuous_of_compact_norm_lem {E : Type*} [NormedAddCommGroup E] {Ω K : Set (AuxStruct22 n)}
    {f : AuxStruct22 n → E} (h_step_54887 : IsOpen Ω) (hK : IsCompact K) (h_step_5514 : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (h0 : ∀ y ∉ K, f y = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.continuousAt (h_step_54887.mem_nhds hy)
  · have h_step_15471 : y ∉ K := fun h => hy (h_step_5514 h)
    have : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h_step_15471] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

private lemma measure_of_continuous_compact_lem {E : Type*} [NormedAddCommGroup E] {Ω K : Set (AuxStruct22 n)}
    {f : AuxStruct22 n → E} (p : ENNReal) (h_step_54887 : IsOpen Ω) (hK : IsCompact K) (h_step_5514 : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ y ∉ K, f y = 0) : MemLp f p volume :=
  (continuous_of_compact_norm_lem h_step_54887 hK h_step_5514 hf h0).memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

private lemma continuous_of_complex_lem_29 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : AuxStruct22 n) : ContinuousOn (fun y => aux_sym_1609 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen h_step_54887 (by simp)
  unfold aux_sym_1609
  fun_prop

private lemma continuous_of_complex_lem_42 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : AuxStruct22 n) : ContinuousOn (fun y => aux_sym_310 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen h_step_54887 (by simp)
  unfold aux_sym_310
  fun_prop


private lemma eq_zero_of_complex_lem_144 {θ : AuxStruct22 n → ℂ} (y : AuxStruct22 n) (hy : y ∉ tsupport θ) (v : AuxStruct22 n) :
    aux_sym_1609 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [aux_sym_1609, this]

private lemma eq_zero_of_complex_lem_157 {θ : AuxStruct22 n → ℂ} (y : AuxStruct22 n) (hy : y ∉ tsupport θ) (v : AuxStruct22 n) :
    aux_sym_310 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [aux_sym_310, this]

private lemma complex_norm_eq_lem_35 (x : ℝ) (z : ℂ) :
    ‖(Real.exp (x / 2) : ℂ) * z‖ ^ 2 = Real.exp x * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma complex_exp_eq_lem_30 (x : ℝ) :
    (Real.exp (x / 2) : ℂ) * (Real.exp (-x / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]

private lemma complex_exp_eq_lem_18 (x : ℝ) :
    (Real.exp (-x / 2) : ℂ) * (Real.exp (x / 2) : ℂ) = 1 := by
  rw [mul_comm, complex_exp_eq_lem_30]

private lemma of_measurable_measure_lem_2 {μ : Measure (AuxStruct22 n)} {f : AuxStruct22 n → EuclideanSpace ℂ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h⟩

private lemma integral_complex_lt_of_measure_lem {μ : Measure (AuxStruct22 n)} (X : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    ∫⁻ y, ENNReal.ofReal (‖(X : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y‖ ^ 2) ∂μ < ⊤ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).1 (Lp.memLp X)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 h.2

private lemma eq_of_complex_lem_858 (g : AuxStruct22 n → ℂ) (y u v : AuxStruct22 n) : aux_sym_1609 g y (u + v) = aux_sym_1609 g y u + aux_sym_1609 g y v := by
  simp only [aux_sym_1609, smul_add, map_add]
  ring

private lemma eq_of_complex_lem_1007 (g : AuxStruct22 n → ℂ) (y : AuxStruct22 n) (c : ℂ) (v : AuxStruct22 n) :
    aux_sym_1609 g y (c • v) = conj c * aux_sym_1609 g y v := by
  have key : ∀ w : AuxStruct22 n, c • w = c.re • w + c.im • (I • w) := by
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
  simp only [aux_sym_1609]
  rw [hI, key v]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  rw [show conj c = (c.re : ℂ) - c.im * I from by apply Complex.ext <;> simp]
  ring_nf
  rw [I_sq]
  ring

private lemma eq_zero_of_complex_lem_93 (g : AuxStruct22 n → ℂ) (y : AuxStruct22 n) : aux_sym_1609 g y 0 = 0 := by
  simp [aux_sym_1609]

private lemma sum_eq_of_complex_lem_60 (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) :
    aux_sym_1609 g y v = ∑ i, conj (v i) * aux_sym_1609 g y (aux_decl_1015 i) := by
  have aux_sym_6589 : v = ∑ i, v i • aux_decl_1015 i := by
    ext j
    simp [aux_decl_1015, Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ s : Finset (Fin n), aux_sym_1609 g y (∑ i ∈ s, v i • aux_decl_1015 i) = ∑ i ∈ s, conj (v i) * aux_sym_1609 g y (aux_decl_1015 i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [eq_zero_of_complex_lem_93]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_complex_lem_858, eq_of_complex_lem_1007, ih]
  conv_lhs => rw [aux_sym_6589]
  exact hsum _

set_option maxHeartbeats 800000 in
theorem integral_norm_le_of_complex_lem_4 (hW : integralComplexNormDef) {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω)
    {g : AuxStruct22 n → ℂ} {F φ₀ φ ψ : AuxStruct22 n → ℝ} (hD : AuxNs4074 Ω g F φ₀) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_step_2902 : ∀ y ∈ Ω, ∀ v, aux_sym_3547 φ₀ y v + 2 * aux_sym_1914 (fun j => aux_sym_310 (fun z => (ψ z : ℂ)) y (aux_decl_1015 j)) * aux_sym_1914 v ≤
      aux_sym_3547 φ y v)
    (η : ℕ → AuxStruct22 n → ℝ) (b : ℝ) (hη : ∀ k, auxDef_8083 Ω fun z => (η k z : ℂ))
    (h_step_22696 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_step_13322 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (hf : aux_sym_127 Ω (fun y => aux_sym_1914 fun j => aux_sym_1609 g y (aux_decl_1015 j)) (φ - ψ) < ⊤)
    (hM : aux_sym_127 Ω F (φ - 2 • ψ) < ⊤) (θ : Fin n → AuxStruct22 n → ℂ) (hθ : ∀ j, auxDef_8083 Ω (θ j)) :
    ‖∑ j, ∫ y, aux_sym_1609 g y (aux_decl_1015 j) * θ j y‖ ^ 2 ≤ 2 * (aux_sym_127 Ω F (φ - 2 • ψ)).toReal *
      ∫ y in Ω, ‖∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
  classical
  have h_step_34121 : MeasurableSet Ω := h_step_54887.measurableSet
  obtain ⟨hgs, h_step_47092, hFc, h_step_10328⟩ := hD
  set w₂ : AuxStruct22 n → ℝ := fun y => φ y - ψ y with h_step_35024
  have hw₂ : ContinuousOn w₂ Ω := hφ.continuousOn.sub hψ.continuousOn
  set K : Set (AuxStruct22 n) := ⋃ j, tsupport (θ j) with h_step_23840
  have hK : IsCompact K := isCompact_iUnion fun j => (hθ j).2.1
  have h_step_5514 : K ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  let vec : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  set aux_sym_6865 : AuxStruct22 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * aux_sym_1609 g y (aux_decl_1015 i) with h_step_37310
  have h_step_27008 : ContinuousOn aux_sym_6865 Ω := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul (continuous_of_complex_lem_29 h_step_54887 hgs _)
  have hfv : MemLp aux_sym_6865 2 (volume.restrict Ω) := by
    refine of_measurable_measure_lem_2 (h_step_27008.aestronglyMeasurable h_step_34121) ?_
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_step_34121 fun y _ => ?_) hf
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold aux_sym_1914
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_step_37310, vec, PiLp.toLp_apply, Pi.sub_apply]
    rw [complex_norm_eq_lem_35, mul_comm]
  set aux_sym_5206 : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hfv.toLp aux_sym_6865 with h_step_2707
  set aux_sym_7835 : AuxStruct22 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => -((Real.exp (w₂ y / 2) : ℂ) * conj (θ i y)) with h_step_16225
  have hav : MemLp aux_sym_7835 2 (volume.restrict Ω) := by
    refine (measure_of_continuous_compact_lem 2 h_step_54887 hK h_step_5514 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul
        (Complex.continuous_conj.comp (hθ i).1.continuous).continuousOn).neg
    · intro y hy
      have : ∀ i, θ i y = 0 := fun i => image_eq_zero_of_notMem_tsupport
        (fun h => hy (mem_iUnion.2 ⟨i, h⟩))
      ext i
      simp [h_step_16225, vec, this]
  set A : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hav.toLp aux_sym_7835 with h_step_53407
  set aux_sym_3308 : {ϑ : AuxStruct22 n → ℂ // auxDef_8083 Ω ϑ} × Fin n × Fin n → AuxStruct22 n → EuclideanSpace ℂ (Fin n) :=
    fun p y => vec fun i => (Real.exp (w₂ y / 2) : ℂ) *
      ((if i = p.2.2 then conj (aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.1)) else 0) -
        (if i = p.2.1 then conj (aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.2)) else 0)) with h_step_33303
  have h_step_37899 : ∀ p, MemLp (aux_sym_3308 p) 2 (volume.restrict Ω) := by
    intro p
    refine (measure_of_continuous_compact_lem 2 h_step_54887 p.1.2.2.1 p.1.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      have h1 := (continuous_of_complex_lem_29 isOpen_univ p.1.2.1.contDiffOn (aux_decl_1015 p.2.1)).mono (subset_univ Ω)
      have h2 := (continuous_of_complex_lem_29 isOpen_univ p.1.2.1.contDiffOn (aux_decl_1015 p.2.2)).mono (subset_univ Ω)
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul ?_
      split_ifs
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub continuousOn_const
      · exact continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact continuousOn_const.sub continuousOn_const
    · intro y hy
      ext i
      simp [h_step_33303, vec, eq_zero_of_complex_lem_144 y hy]
  set D : {ϑ : AuxStruct22 n → ℂ // auxDef_8083 Ω ϑ} × Fin n × Fin n → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun p => (h_step_37899 p).toLp (aux_sym_3308 p) with h_step_7547
  set Z : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range D))ᗮ with h_step_28647
  have h_step_42417 : ∀ X, (∀ p, ⟪D p, X⟫_ℂ = 0) → X ∈ Z := by
    intro X hX
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hX p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h_step_12831 : ∀ p X, ⟪D p, X⟫_ℂ = ∫ y in Ω, (Real.exp (w₂ y / 2) : ℂ) *
      (aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.1) * (X : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y p.2.2 -
        aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.2) * (X : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y p.2.1) := by
    intro p X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(h_step_37899 p).coeFn_toLp] with y hy
    simp only [h_step_7547]
    rw [hy, PiLp.inner_apply]
    simp only [h_step_33303, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, map_sub, Complex.conj_ofReal,
      apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set bv : {ϑ : AuxStruct22 n → ℂ // auxDef_8083 Ω ϑ} → AuxStruct22 n → EuclideanSpace ℂ (Fin n) :=
    fun ϑ y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * conj (aux_sym_310 ϑ.1 y (aux_decl_1015 i)) with h_step_8396
  have hbv : ∀ ϑ, MemLp (bv ϑ) 2 (volume.restrict Ω) := by
    intro ϑ
    refine (measure_of_continuous_compact_lem 2 h_step_54887 ϑ.2.2.1 ϑ.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul
        (Complex.continuous_conj.comp_continuousOn
          ((continuous_of_complex_lem_42 isOpen_univ ϑ.2.1.contDiffOn _).mono (subset_univ Ω)))
    · intro y hy
      ext i
      simp [h_step_8396, vec, eq_zero_of_complex_lem_157 y hy]
  set B : {ϑ : AuxStruct22 n → ℂ // auxDef_8083 Ω ϑ} → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun ϑ => (hbv ϑ).toLp (bv ϑ) with h_step_18648
  have h_step_5133 : aux_sym_5206 ∈ Z := by
    refine h_step_42417 aux_sym_5206 fun p => ?_
    rw [h_step_12831]
    have aux_sym_4395 := p.1.2
    calc _ = ∫ y in Ω, (aux_sym_1609 g y (aux_decl_1015 p.2.2) * aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.1) -
          aux_sym_1609 g y (aux_decl_1015 p.2.1) * aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hfv.coeFn_toLp] with y hy
          simp only [h_step_2707]
          rw [hy]
          simp only [h_step_37310, vec, PiLp.toLp_apply]
          linear_combination (aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.1) * aux_sym_1609 g y (aux_decl_1015 p.2.2) -
            aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.2) * aux_sym_1609 g y (aux_decl_1015 p.2.1)) * complex_exp_eq_lem_30 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_eq_zero_of_complex_lem h_step_54887 hgs aux_sym_4395 _ _
          · intro y hy
            rw [eq_zero_of_complex_lem_144 y (fun h => hy (aux_sym_4395.2.2 h)), eq_zero_of_complex_lem_144 y (fun h => hy (aux_sym_4395.2.2 h))]
            ring
  have hc : ∀ (ϑ : {ϑ : AuxStruct22 n → ℂ // auxDef_8083 Ω ϑ}) y v,
      conj (aux_sym_310 ϑ.1 y v) = aux_sym_1609 (fun z => conj (ϑ.1 z)) y v := by
    intro ϑ y v
    have := eq_of_complex_deriv_lem_21 (θ := fun z => conj (ϑ.1 z)) (y := y)
      ((of_complex_lem_87 ϑ.2).1.differentiable (by simp) y) v
    simp only [Complex.conj_conj] at this
    rw [this, Complex.conj_conj]
  have h_step_10233 : ∀ ϑ, B ϑ ∈ Z := by
    intro ϑ
    refine h_step_42417 (B ϑ) fun p => ?_
    rw [h_step_12831]
    calc _ = ∫ y in Ω, (aux_sym_1609 (fun z => conj (ϑ.1 z)) y (aux_decl_1015 p.2.2) * aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.1) -
          aux_sym_1609 (fun z => conj (ϑ.1 z)) y (aux_decl_1015 p.2.1) * aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hbv ϑ).coeFn_toLp] with y hy
          simp only [h_step_18648]
          rw [hy]
          simp only [h_step_8396, vec, PiLp.toLp_apply]
          rw [← hc, ← hc]
          linear_combination (aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.1) * conj (aux_sym_310 ϑ.1 y (aux_decl_1015 p.2.2)) -
            aux_sym_1609 p.1.1 y (aux_decl_1015 p.2.2) * conj (aux_sym_310 ϑ.1 y (aux_decl_1015 p.2.1))) * complex_exp_eq_lem_30 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact integral_eq_zero_of_complex_lem h_step_54887 (of_complex_lem_87 ϑ.2).1.contDiffOn p.1.2 _ _
          · intro y hy
            rw [eq_zero_of_complex_lem_144 y (fun h => hy (p.1.2.2.2 h)), eq_zero_of_complex_lem_144 y (fun h => hy (p.1.2.2.2 h))]
            ring
  set A' := Z.starProjection A with h_step_29228
  have h_step_18413 : A' ∈ Z := Z.starProjection_apply_mem A
  have h_step_32509 : A - A' ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal A
  have hA1 : ⟪aux_sym_5206, A⟫_ℂ = ⟪aux_sym_5206, A'⟫_ℂ := by
    have := Z.inner_right_of_mem_orthogonal h_step_5133 h_step_32509
    rwa [inner_sub_right, sub_eq_zero] at this
  have hA2 : ∀ ϑ, ⟪B ϑ, A⟫_ℂ = ⟪B ϑ, A'⟫_ℂ := fun ϑ => by
    have := Z.inner_right_of_mem_orthogonal (h_step_10233 ϑ) h_step_32509
    rwa [inner_sub_right, sub_eq_zero] at this
  set α' : AuxStruct22 n → AuxStruct22 n :=
    fun y i => (Real.exp (w₂ y / 2) : ℂ) * (A' : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y i with h_step_34804
  set t : AuxStruct22 n → ℂ := fun y => (Real.exp (φ y - 2 * ψ y) : ℂ) * ∑ j, conj (aux_sym_1609 (θ j) y (aux_decl_1015 j))
    with h_step_40009
  have hα : AEStronglyMeasurable α' (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun y => (Real.exp (w₂ y / 2) : ℂ)) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).aestronglyMeasurable h_step_34121
    have h2 : AEStronglyMeasurable (fun y => WithLp.ofLp ((A' : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y))
        (volume.restrict Ω) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable A')
    exact h1.smul h2
  have h_step_8430 : aux_sym_127 Ω (fun y => aux_sym_1914 (α' y)) (φ - ψ) < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun h_step_34121 fun y _ => ?_) (integral_complex_lt_of_measure_lem A')
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold aux_sym_1914
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_step_34804, Pi.sub_apply]
    rw [complex_norm_eq_lem_35, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp [h_step_35024]
  have h_step_36284 : ∀ j, ContinuousOn (fun y => aux_sym_1609 (θ j) y (aux_decl_1015 j)) Ω := fun j =>
    (continuous_of_complex_lem_29 isOpen_univ (hθ j).1.contDiffOn _).mono (subset_univ _)
  have hφ₁ : ContinuousOn (fun y => φ y - 2 * ψ y) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have ht : AEStronglyMeasurable t (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ h_step_34121
    exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ₁)).mul
      (continuousOn_finsetSum _ fun j _ => Complex.continuous_conj.comp_continuousOn (h_step_36284 j))
  set R : ℝ := ∫ y in Ω, ‖∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) with h_step_40938
  have h_step_21673 : IntegrableOn (fun y => ‖∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y)) Ω := by
    refine (memLp_one_iff_integrable.1 (measure_of_continuous_compact_lem 1 h_step_54887 hK h_step_5514 ?_ ?_)).integrableOn
    · exact ((continuous_norm.comp_continuousOn (continuousOn_finsetSum _ fun j _ => h_step_36284 j)).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₁)
    · intro y hy
      have : ∀ j, aux_sym_1609 (θ j) y (aux_decl_1015 j) = 0 := fun j =>
        eq_zero_of_complex_lem_144 y (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _
      simp [this]
  have h_step_41314 : aux_sym_127 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal R := by
    rw [h_step_40938, ofReal_integral_eq_lintegral_ofReal h_step_21673 (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun h_step_34121 fun y _ => ?_
    congr 1
    simp only [h_step_40009]
    rw [← map_sum, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have e : Real.exp (φ y - 2 * ψ y) ^ 2 * Real.exp (-(φ y - 2 * ψ y)) = Real.exp (φ y - 2 * ψ y) := by
      rw [sq, mul_assoc, ← Real.exp_add]
      simp
    linear_combination (‖∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j)‖ ^ 2) * e
  have hT : ∀ ϑ, auxDef_8083 Ω ϑ → ∫ y in Ω, (∑ j, α' y j * aux_sym_310 ϑ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
    intro ϑ aux_sym_4395
    have ha : ∫ y in Ω, (∑ j, α' y j * aux_sym_310 ϑ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ⟪B ⟨ϑ, aux_sym_4395⟩, A'⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, aux_sym_4395⟩).coeFn_toLp] with y hy
      simp only [h_step_18648]
      rw [hy, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_step_8396, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, h_step_34804]
      have e1 : w₂ y / 2 + -(φ y - ψ y) = -(w₂ y) / 2 := by simp only [h_step_35024]; ring
      have e : (Real.exp (w₂ y / 2) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = (Real.exp (-(w₂ y) / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, e1]
      linear_combination ((A' : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y i * aux_sym_310 ϑ y (aux_decl_1015 i)) * e
    have hc' : ⟪B ⟨ϑ, aux_sym_4395⟩, A⟫_ℂ = ∫ y in Ω, -∑ i, conj (θ i y) * aux_sym_310 ϑ y (aux_decl_1015 i) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, aux_sym_4395⟩).coeFn_toLp, hav.coeFn_toLp] with y hy hy'
      simp only [h_step_18648, h_step_53407]
      rw [hy, hy', PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h_step_8396, h_step_16225, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      linear_combination (-(conj (θ i y)) * aux_sym_310 ϑ y (aux_decl_1015 i)) * complex_exp_eq_lem_18 (w₂ y)
    have h_step_29459 : ∀ i, Integrable (fun y => conj (θ i y) * aux_sym_310 ϑ y (aux_decl_1015 i)) := fun i => by
      refine memLp_one_iff_integrable.1 (measure_of_continuous_compact_lem 1 h_step_54887 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp (hθ i).1.continuous).mul
          (continuousOn_univ.1 (continuous_of_complex_lem_42 isOpen_univ aux_sym_4395.1.contDiffOn _))).continuousOn
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have h_step_13889 : ∀ i, Integrable (fun y => conj (aux_sym_1609 (θ i) y (aux_decl_1015 i)) * ϑ y) := fun i => by
      refine memLp_one_iff_integrable.1 (measure_of_continuous_compact_lem 1 h_step_54887 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp
          (continuousOn_univ.1 (continuous_of_complex_lem_29 isOpen_univ (hθ i).1.contDiffOn _))).mul
          aux_sym_4395.1.continuous).continuousOn
      · intro y hy
        simp [eq_zero_of_complex_lem_144 y hy]
    have h_step_10237 : ∀ i, ∫ y, conj (θ i y) * aux_sym_310 ϑ y (aux_decl_1015 i) = -∫ y, conj (aux_sym_1609 (θ i) y (aux_decl_1015 i)) * ϑ y :=
      fun i => by
        rw [integral_eq_of_complex_lem_8 h_step_54887 ((of_complex_lem_87 (hθ i)).1.of_le (by simp)).contDiffOn aux_sym_4395 (aux_decl_1015 i)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [eq_of_complex_deriv_lem_21 ((hθ i).1.differentiable (by simp) y)]
    calc _ = ⟪B ⟨ϑ, aux_sym_4395⟩, A'⟫_ℂ := ha
      _ = ⟪B ⟨ϑ, aux_sym_4395⟩, A⟫_ℂ := (hA2 _).symm
      _ = ∫ y in Ω, -∑ i, conj (θ i y) * aux_sym_310 ϑ y (aux_decl_1015 i) := hc'
      _ = ∫ y, -∑ i, conj (θ i y) * aux_sym_310 ϑ y (aux_decl_1015 i) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have : ∀ i, θ i y = 0 := fun i =>
            image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
          simp [this]
      _ = ∑ i, ∫ y, conj (aux_sym_1609 (θ i) y (aux_decl_1015 i)) * ϑ y := by
          rw [integral_neg, integral_finsetSum _ fun i _ => h_step_29459 i]
          simp only [h_step_10237, Finset.sum_neg_distrib, neg_neg]
      _ = ∫ y, ∑ i, conj (aux_sym_1609 (θ i) y (aux_decl_1015 i)) * ϑ y :=
          (integral_finsetSum _ fun i _ => h_step_13889 i).symm
      _ = ∫ y in Ω, ∑ i, conj (aux_sym_1609 (θ i) y (aux_decl_1015 i)) * ϑ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport (fun h => hy (aux_sym_4395.2.2 h))]
      _ = _ := by
          refine setIntegral_congr_fun h_step_34121 fun y _ => ?_
          simp only [h_step_40009]
          have e : (Real.exp (φ y - 2 * ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            simp
          rw [← Finset.sum_mul]
          linear_combination (-((∑ i, conj (aux_sym_1609 (θ i) y (aux_decl_1015 i))) * ϑ y)) * e
  have hS : ∀ ϑ, auxDef_8083 Ω ϑ → ∀ j k, ∫ y in Ω, (α' y k * aux_sym_1609 ϑ y (aux_decl_1015 j) - α' y j * aux_sym_1609 ϑ y (aux_decl_1015 k)) = 0 := by
    intro ϑ aux_sym_4395 j k
    have h0 : ⟪D (⟨ϑ, aux_sym_4395⟩, j, k), A'⟫_ℂ = 0 :=
      (Submodule.span ℂ (Set.range D)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨(⟨ϑ, aux_sym_4395⟩, j, k), rfl⟩) h_step_18413
    rw [h_step_12831] at h0
    rw [← h0]
    congr 1
    ext y
    simp only [h_step_34804]
    ring
  have hL := integral_ennreal_le_of_complex_lem hW h_step_54887 h_step_47092 (fun y hy v => (h_step_10328 y hy).2 v |>.1) hφ hψ h_step_2902 η b hη h_step_22696 h_step_13322 α' t
    hα ht h_step_8430 (h_step_41314 ▸ ENNReal.ofReal_lt_top) hT hS
  have h_step_45485 : ∀ i, Integrable (fun y => aux_sym_1609 g y (aux_decl_1015 i) * θ i y) := fun i => by
    refine memLp_one_iff_integrable.1 (measure_of_continuous_compact_lem 1 h_step_54887 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
    · exact (continuous_of_complex_lem_29 h_step_54887 hgs _).mul (hθ i).1.continuous.continuousOn
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have h_step_6398 : ‖∑ j, ∫ y, aux_sym_1609 g y (aux_decl_1015 j) * θ j y‖ = ‖⟪aux_sym_5206, A⟫_ℂ‖ := by
    have h : ⟪aux_sym_5206, A⟫_ℂ = -conj (∑ j, ∫ y, aux_sym_1609 g y (aux_decl_1015 j) * θ j y) := by
      calc ⟪aux_sym_5206, A⟫_ℂ = ∫ y in Ω, -conj (∑ j, aux_sym_1609 g y (aux_decl_1015 j) * θ j y) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hfv.coeFn_toLp, hav.coeFn_toLp] with y hy hy'
            simp only [h_step_2707, h_step_53407]
            rw [hy, hy', PiLp.inner_apply, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [h_step_37310, h_step_16225, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
              Complex.conj_ofReal]
            linear_combination (-(conj (aux_sym_1609 g y (aux_decl_1015 i)) * conj (θ i y))) *
              complex_exp_eq_lem_18 (w₂ y)
        _ = ∫ y, -conj (∑ j, aux_sym_1609 g y (aux_decl_1015 j) * θ j y) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
            have : ∀ i, θ i y = 0 := fun i =>
              image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
            simp [this]
        _ = _ := by rw [integral_neg, integral_conj, integral_finsetSum _ fun i _ => h_step_45485 i]
    rw [h, norm_neg, Complex.norm_conj]
  have aux_sym_5782 : ‖⟪aux_sym_5206, A'⟫_ℂ‖ₑ ^ 2 ≤ aux_sym_127 Ω F (φ - 2 • ψ) *
      ∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (α' y) * Real.exp (-φ y)) := by
    set a : AuxStruct22 n → ℝ := fun y => F y * Real.exp (-(φ y - 2 * ψ y)) with h_step_39045
    set c : AuxStruct22 n → ℝ := fun y => aux_sym_3547 φ₀ y (α' y) * Real.exp (-φ y) with h_step_47321
    have aux_sym_2202 : ∀ᵐ y ∂(volume.restrict Ω), ‖⟪(aux_sym_5206 : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y,
        (A' : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (a y)) * ENNReal.ofReal (Real.sqrt (c y)) := by
      filter_upwards [hfv.coeFn_toLp, ae_restrict_mem h_step_34121] with y hy h_step_35791
      simp only [h_step_2707]
      rw [hy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_step_10202 : ∀ i, (A' : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y i =
          (Real.exp (-(w₂ y) / 2) : ℂ) * α' y i := by
        intro i
        simp only [h_step_34804]
        rw [← mul_assoc, complex_exp_eq_lem_18, one_mul]
      have hinner : ⟪aux_sym_6865 y, (A' : AuxStruct22 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ =
          (Real.exp (-(w₂ y)) : ℂ) * conj (aux_sym_1609 g y (α' y)) := by
        rw [PiLp.inner_apply, sum_eq_of_complex_lem_60, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_step_37310, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          Complex.conj_conj, h_step_10202]
        have e : (Real.exp (-(w₂ y) / 2) : ℂ) * (Real.exp (-(w₂ y) / 2) : ℂ) = (Real.exp (-(w₂ y)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (conj (aux_sym_1609 g y (aux_decl_1015 i)) * α' y i) * e
      rw [hinner, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      obtain ⟨hF0, h_step_15357⟩ := h_step_10328 y h_step_35791
      obtain ⟨h_step_17229, hdb⟩ := h_step_15357 (α' y)
      have h1 : ‖aux_sym_1609 g y (α' y)‖ ≤ Real.sqrt (F y * aux_sym_3547 φ₀ y (α' y)) := Real.le_sqrt_of_sq_le hdb
      have hex : Real.exp (-(φ y - 2 * ψ y)) * Real.exp (-φ y) = Real.exp (-(w₂ y)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [h_step_35024]
        ring
      have hac : a y * c y = (F y * aux_sym_3547 φ₀ y (α' y)) * Real.exp (-(w₂ y)) ^ 2 := by
        simp only [h_step_39045, h_step_47321]
        linear_combination (F y * aux_sym_3547 φ₀ y (α' y)) * hex
      rw [← Real.sqrt_mul (mul_nonneg hF0 (Real.exp_pos _).le), hac,
        Real.sqrt_mul (mul_nonneg hF0 h_step_17229), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have aux_sym_4200 : ∀ u : AuxStruct22 n → ℝ, ContinuousOn u Ω →
        AEStronglyMeasurable (fun y => Real.exp (u y)) (volume.restrict Ω) := fun u hu =>
      (Real.continuous_exp.comp_continuousOn hu).aestronglyMeasurable h_step_34121
    have aux_sym_10627 : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (a y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hFc.aestronglyMeasurable h_step_34121).mul (aux_sym_4200 _ hφ₁.neg)).aemeasurable)
    have hL2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ₀) y) Ω :=
      (h_step_47092.fderiv_of_isOpen h_step_54887 (m := 1) (by simp)).continuousOn_fderiv_of_isOpen h_step_54887 le_rfl
    have hlm : AEStronglyMeasurable (fun y => aux_sym_3547 φ₀ y (α' y)) (volume.restrict Ω) := by
      have h_step_16059 := (hL2.aestronglyMeasurable h_step_34121).prodMk hα
      have hcont : Continuous (fun p : (AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) × AuxStruct22 n =>
          (p.1 p.2 p.2 + p.1 (I • p.2) (I • p.2)) / 4) := by fun_prop
      refine (hcont.comp_aestronglyMeasurable h_step_16059).congr (ae_of_all _ fun y => ?_)
      simp only [aux_sym_3547]
    have aux_sym_2239 : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (c y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hlm.mul (aux_sym_4200 _ hφ.continuousOn.neg)).aemeasurable)
    have hsq : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) = ENNReal.ofReal x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt hx]
      · rw [Real.sqrt_eq_zero'.2 hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two aux_sym_10627 aux_sym_2239
    simp only [Pi.mul_apply, hsq] at hH
    have h_step_35130 : ‖⟪aux_sym_5206, A'⟫_ℂ‖ₑ ≤ (aux_sym_127 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ)) := by
      rw [L2.inner_def]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae aux_sym_2202).trans ?_)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun y => ?_
      simp [h_step_39045, nsmul_eq_mul]
    calc ‖⟪aux_sym_5206, A'⟫_ℂ‖ₑ ^ 2 ≤ ((aux_sym_127 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left' h_step_35130 2
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have h_step_12408 : 0 ≤ R := setIntegral_nonneg h_step_34121 fun y _ => by positivity
  have h_step_26588 : ENNReal.ofReal (‖⟪aux_sym_5206, A'⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (aux_sym_127 Ω F (φ - 2 • ψ)).toReal * R) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine aux_sym_5782.trans ?_
    calc aux_sym_127 Ω F (φ - 2 • ψ) * ∫⁻ y in Ω, ENNReal.ofReal (aux_sym_3547 φ₀ y (α' y) * Real.exp (-φ y))
        ≤ aux_sym_127 Ω F (φ - 2 • ψ) * (2 * ENNReal.ofReal R) := by
          rw [← h_step_41314]
          gcongr
      _ = ENNReal.ofReal (2 * (aux_sym_127 Ω F (φ - 2 • ψ)).toReal * R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_ofNat]
          ring
  rw [h_step_6398, hA1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_step_26588

end aux_sym_5167.AuxNs5459.MeasurableMeasureNs43
