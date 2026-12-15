import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1632

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4 IsCompactAbsExistsPred)

theorem deriv_supp_norm_eq_zero_lem {n : ℕ} {K O : Set (Space2 n)} (hK : IsCompact K) (hO : IsOpen O) (h_step_hyp_29270 : K ⊆ O) :
    ∃ ζ : Space2 n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ζ z = 1 := by
  obtain ⟨δ, hδ, h_mem_hyp_2402⟩ := hK.exists_cthickening_subset_open hO h_step_hyp_29270
  have hint : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨f, hf1, core_arithmetic_eq_zero_lem_46, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, Space2 n)
    (n := ⊤) hK.isClosed hint
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (core_arithmetic_eq_zero_lem_46 x h)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, hsupp.trans h_mem_hyp_2402, ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    exact (eventually_nhdsSet_iff_forall.mp hf1) y hy

theorem convex_measure_eq_zero_lem_992 {n : ℕ} {g : Space2 n → ℂ} {y : Space2 n} {c : ℂ} (h : g =ᶠ[𝓝 y] fun _ => c)
    (v : Space2 n) : derivDef_8 g y v = 0 ∧ derivDef_32 g y v = 0 := by
  have hf : fderiv ℝ g y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  simp [Hyperbolic.derivDef_8, Hyperbolic.derivDef_32, hf]

theorem cont_eq_lem_66 (hF : DiffSumStruct) {n : ℕ} {g : Space2 n → ℂ} (hg : ContDiff ℝ ∞ g)
    (matrix_linear_mem_lem_2216 : HasCompactSupport g) (v : Space2 n) :
    Continuous (fun y => derivDef_8 g y v) ∧ HasCompactSupport (fun y => derivDef_8 g y v) ∧
      Continuous (fun y => derivDef_32 g y v) ∧ HasCompactSupport (fun y => derivDef_32 g y v) := by
  have hs : ∀ y, y ∉ tsupport g → derivDef_8 g y v = 0 ∧ derivDef_32 g y v = 0 := fun y hy =>
    convex_measure_eq_zero_lem_992 ((notMem_tsupport_iff_eventuallyEq.mp hy).trans (by rfl)) v
  refine ⟨continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).1.continuousAt,
    matrix_linear_mem_lem_2216.mono' fun y hy => ?_,
    continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).2.continuousAt,
    matrix_linear_mem_lem_2216.mono' fun y hy => ?_⟩
  · by_contra h; exact hy (hs y h).1
  · by_contra h; exact hy (hs y h).2

theorem polynomial_rings_eq_of_inj_lem_26 {n : ℕ} {f g : Space2 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (matrix_linear_mem_lem_2216 : HasCompactSupport g) : Integrable (fun y => f y * g y) :=
  hf.integrable_mul (hg.memLp_of_hasCompactSupport matrix_linear_mem_lem_2216 (p := 2))

theorem convex_measure_eq_of_cont_lem_22 {n : ℕ} {f g : Space2 n → ℂ} (hg : Continuous g) (matrix_linear_mem_lem_2216 : HasCompactSupport g)
    (hf : MemLp f 2) : MemLp (fun y => g y * f y) 2 :=
  (hg.memLp_top_of_hasCompactSupport matrix_linear_mem_lem_2216 volume).fun_mul hf

theorem ideal_exists_of_prime_lem (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (hW : IsIntegrableExpNormNeZeroPred) : IsIntegrableExpIntegralLePred := by
  intro n O φ τ α b hO hφ hτ hα hb h_step_hyp_45394 log_height_le_lem_26
  obtain ⟨h_mem_hyp_4058, h_eq_hyp_2388, h_step_hyp_63080, h_le_hyp_8702⟩ := hτ
  obtain ⟨ζ, h_step_hyp_45898, h_step_hyp_47580, h_mem_hyp_3624, hζ1⟩ := deriv_supp_norm_eq_zero_lem h_eq_hyp_2388 hO h_step_hyp_63080
  obtain ⟨ζ', h_step_hyp_55288, h_step_hyp_31336, h_step_hyp_50172, h_step_hyp_16838⟩ := deriv_supp_norm_eq_zero_lem h_step_hyp_47580 hO h_mem_hyp_3624
  have hF := matrix_linear_eq_lem_7804.first
  have hS := matrix_linear_eq_lem_7804.second
  set h_step_hyp_43366 : Space2 n → ℂ := fun y => ((ζ y : ℝ) : ℂ) with h_step_hyp_42166
  have h_step_hyp_26668 : ContDiff ℝ ∞ h_step_hyp_43366 := Complex.ofRealCLM.contDiff.comp h_step_hyp_45898
  have h_step_hyp_7142 : HasCompactSupport h_step_hyp_43366 := h_step_hyp_47580.comp_left Complex.ofReal_zero
  have hout : ∀ y, y ∉ tsupport ζ → ζ y = 0 ∧ ∀ v, derivDef_8 h_step_hyp_43366 y v = 0 ∧ derivDef_32 h_step_hyp_43366 y v = 0 :=
    fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy, fun v => convex_measure_eq_zero_lem_992 (c := 0)
      ((notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by simp [h_step_hyp_42166, hz]) v⟩
  have core_arithmetic_prop_lem_2620 : ∀ y ∈ tsupport τ, ζ y = 1 ∧ ∀ v, derivDef_8 h_step_hyp_43366 y v = 0 ∧ derivDef_32 h_step_hyp_43366 y v = 0 :=
    fun y hy => ⟨(hζ1 y hy).self_of_nhds, fun v => convex_measure_eq_zero_lem_992 (c := 1)
      ((hζ1 y hy).mono fun z hz => by simp [h_step_hyp_42166, hz]) v⟩
  set h_step_hyp_12094 : Space2 n → ℝ := fun y => ζ' y * φ y with h_step_hyp_17256
  have hφt : ContDiff ℝ ∞ h_step_hyp_12094 := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact h_step_hyp_55288.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hy))
    · have h0 : h_step_hyp_12094 =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (h_step_hyp_50172 h)).mono fun z hz => by
          simp [h_step_hyp_17256, show ζ' z = 0 from hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have h_supp_mem_hyp_24 : ∀ y ∈ tsupport ζ, h_step_hyp_12094 =ᶠ[𝓝 y] φ := fun y hy =>
    (h_step_hyp_16838 y hy).mono fun z hz => by simp [h_step_hyp_17256, hz]
  set h_eq_hyp_2246 := O.indicator α with h_step_hyp_35226
  set IsCoreArithmeticLePred324 := O.indicator b with h_step_hyp_46298
  have h_step_hyp_57460 : MemLp h_eq_hyp_2246 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hα
  have hbO : MemLp IsCoreArithmeticLePred324 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hb
  have h_step_hyp_29192 : ∀ j, MemLp (fun y => h_eq_hyp_2246 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' h_step_hyp_57460
  set c : Fin n → Space2 n → ℂ := fun j y => (Real.exp (-h_step_hyp_12094 y) : ℂ) * derivDef_8 h_step_hyp_43366 y (convexMeasureDef_898 j) with h_step_hyp_13634
  have hc : ∀ j, Continuous (c j) ∧ HasCompactSupport (c j) := fun j => by
    obtain ⟨h1, h2, -, -⟩ := cont_eq_lem_66 hF h_step_hyp_26668 h_step_hyp_7142 (convexMeasureDef_898 j)
    exact ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)).mul h1,
      h2.mul_left⟩
  set h_step_hyp_12238 : Space2 n → Space2 n := fun y => h_step_hyp_43366 y • h_eq_hyp_2246 y with h_step_hyp_15450
  set mvpolyPolyDef_504 : Space2 n → ℂ := fun y => h_step_hyp_43366 y * IsCoreArithmeticLePred324 y + ∑ j, c j y * h_eq_hyp_2246 y j with h_step_hyp_6268
  set γ : Fin n → Fin n → Space2 n → ℂ :=
    fun j k y => derivDef_32 h_step_hyp_43366 y (convexMeasureDef_898 j) * h_eq_hyp_2246 y k - derivDef_32 h_step_hyp_43366 y (convexMeasureDef_898 k) * h_eq_hyp_2246 y j with h_step_hyp_11090
  have hαt : MemLp h_step_hyp_12238 2 := (h_step_hyp_26668.continuous.memLp_top_of_hasCompactSupport h_step_hyp_7142 volume).smul h_step_hyp_57460
  have h_step_hyp_3146 : ∀ j, MemLp (fun y => h_step_hyp_12238 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hαt
  have hbt : MemLp mvpolyPolyDef_504 2 := (convex_measure_eq_of_cont_lem_22 h_step_hyp_26668.continuous h_step_hyp_7142 hbO).add
    (memLp_finsetSum _ fun j _ => convex_measure_eq_of_cont_lem_22 (hc j).1 (hc j).2 (h_step_hyp_29192 j))
  have hγ : ∀ j k, MemLp (γ j k) 2 := fun j k => by
    obtain ⟨-, -, hj1, hj2⟩ := cont_eq_lem_66 hF h_step_hyp_26668 h_step_hyp_7142 (convexMeasureDef_898 j)
    obtain ⟨-, -, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := cont_eq_lem_66 hF h_step_hyp_26668 h_step_hyp_7142 (convexMeasureDef_898 k)
    exact (convex_measure_eq_of_cont_lem_22 hj1 hj2 (h_step_hyp_29192 k)).sub (convex_measure_eq_of_cont_lem_22 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 (h_step_hyp_29192 j))
  obtain ⟨R, hR⟩ : ∃ R, tsupport ζ ⊆ closedBall 0 R := h_step_hyp_47580.isBounded.subset_closedBall 0
  have h_step_hyp_974 : ∀ y : Space2 n, R < ‖y‖ → y ∉ tsupport ζ := fun y hy h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have h_supp_subset_hyp_30 : tsupport h_step_hyp_43366 ⊆ tsupport ζ := tsupport_comp_subset Complex.ofReal_zero ζ
  have h_step_hyp_38332 : IsIntegralEqPred4 univ h_step_hyp_12238 γ := by
    intro θ hθ j k
    simp only [Measure.restrict_univ]
    set ψ : Space2 n → ℂ := fun z => θ z * h_step_hyp_43366 z with h_step_hyp_62774
    have hψ : IsSuppSubsetPred4 O ψ :=
      (hS.parts n O θ h_step_hyp_43366 (convexMeasureDef_898 j) hO hθ.1.contDiffOn ⟨h_step_hyp_26668, h_step_hyp_7142, h_supp_subset_hyp_30.trans h_mem_hyp_3624⟩).1
    have hc0 := h_step_hyp_45394 ψ hψ j k
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hc0
    have hdψ : ∀ y v, derivDef_32 ψ y v = θ y * derivDef_32 h_step_hyp_43366 y v + derivDef_32 θ y v * h_step_hyp_43366 y := fun y v =>
      (hF.ring n θ h_step_hyp_43366 y v (hθ.1.differentiable (by simp) y)
        (h_step_hyp_26668.differentiable (by simp) y)).2.2.2.2.2
    have hA : ∀ y, O.indicator (fun y => α y k * derivDef_32 ψ y (convexMeasureDef_898 j) - α y j * derivDef_32 ψ y (convexMeasureDef_898 k)) y
        = γ j k y * θ y + (h_step_hyp_12238 y k * derivDef_32 θ y (convexMeasureDef_898 j) - h_step_hyp_12238 y j * derivDef_32 θ y (convexMeasureDef_898 k)) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        simp only [h_step_hyp_11090, h_step_hyp_15450, h_step_hyp_35226, indicator_of_mem hy, hdψ, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        simp [h_step_hyp_11090, h_step_hyp_15450, h_step_hyp_35226, indicator_of_notMem hy]
    have hi1 : Integrable (fun y => γ j k y * θ y) := polynomial_rings_eq_of_inj_lem_26 (hγ j k) hθ.1.continuous hθ.2.1
    have norm_le_lem_352 : Integrable (fun y => h_step_hyp_12238 y k * derivDef_32 θ y (convexMeasureDef_898 j) - h_step_hyp_12238 y j * derivDef_32 θ y (convexMeasureDef_898 k)) := by
      obtain ⟨-, -, hj1, hj2⟩ := cont_eq_lem_66 hF hθ.1 hθ.2.1 (convexMeasureDef_898 j)
      obtain ⟨-, -, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := cont_eq_lem_66 hF hθ.1 hθ.2.1 (convexMeasureDef_898 k)
      exact (polynomial_rings_eq_of_inj_lem_26 (h_step_hyp_3146 k) hj1 hj2).sub (polynomial_rings_eq_of_inj_lem_26 (h_step_hyp_3146 j) schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694)
    rw [← integral_indicator hO.measurableSet] at hc0
    simp only [hA] at hc0
    rw [integral_add hi1 norm_le_lem_352] at hc0
    linear_combination hc0
  have h_step_hyp_42360 : IsSumIntegralEqPred univ (fun y => Real.exp (-h_step_hyp_12094 y) • h_step_hyp_12238 y) mvpolyPolyDef_504 := by
    intro θ hθ
    simp only [Measure.restrict_univ]
    set ψ : Space2 n → ℂ := fun z => θ z * h_step_hyp_43366 z with h_step_hyp_62774
    have hψ : IsSuppSubsetPred4 O ψ :=
      (hS.parts n O θ h_step_hyp_43366 0 hO hθ.1.contDiffOn ⟨h_step_hyp_26668, h_step_hyp_7142, h_supp_subset_hyp_30.trans h_mem_hyp_3624⟩).1
    have core_arithmetic_exists_lem_828 := log_height_le_lem_26 ψ hψ
    have hdψ : ∀ y v, derivDef_8 ψ y v = θ y * derivDef_8 h_step_hyp_43366 y v + derivDef_8 θ y v * h_step_hyp_43366 y := fun y v =>
      (hF.ring n θ h_step_hyp_43366 y v (hθ.1.differentiable (by simp) y)
        (h_step_hyp_26668.differentiable (by simp) y)).2.2.2.2.1
    set S : Space2 n → ℂ := fun y => ∑ j, h_eq_hyp_2246 y j * (c j y * θ y) with h_step_hyp_29150
    have hP : ∀ y, O.indicator (fun y => b y * ψ y) y = IsCoreArithmeticLePred324 y * (h_step_hyp_43366 y * θ y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, h_step_hyp_46298, indicator_of_mem hy, h_step_hyp_62774]
        ring
      · rw [indicator_of_notMem hy, h_step_hyp_46298, indicator_of_notMem hy, zero_mul]
    have hQ : ∀ y, O.indicator (fun y => ∑ j, (Real.exp (-φ y) • α y) j * derivDef_8 ψ y (convexMeasureDef_898 j)) y
        = (∑ j, (Real.exp (-h_step_hyp_12094 y) • h_step_hyp_12238 y) j * derivDef_8 θ y (convexMeasureDef_898 j)) + S y := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ tsupport ζ
        · have he : h_step_hyp_12094 y = φ y := (h_supp_mem_hyp_24 y hz).self_of_nhds
          simp only [h_step_hyp_29150, h_step_hyp_13634, h_step_hyp_15450, h_step_hyp_35226, indicator_of_mem hy, he, hdψ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          ring
        · obtain ⟨h1, h2⟩ := hout y hz
          have h3 : h_step_hyp_43366 y = 0 := by simp [h_step_hyp_42166, h1]
          simp only [h_step_hyp_29150, h_step_hyp_13634, h_step_hyp_15450, hdψ, (h2 _).1, h3, mul_zero, zero_mul, add_zero,
            smul_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
      · rw [indicator_of_notMem hy]
        simp [h_step_hyp_29150, h_step_hyp_15450, h_step_hyp_35226, indicator_of_notMem hy]
    have h_step_hyp_54822 : ∀ y, mvpolyPolyDef_504 y * θ y = IsCoreArithmeticLePred324 y * (h_step_hyp_43366 y * θ y) + S y := by
      intro y
      simp only [h_step_hyp_6268, h_step_hyp_29150, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have val_fld_2604 : Integrable (fun y => IsCoreArithmeticLePred324 y * (h_step_hyp_43366 y * θ y)) :=
      polynomial_rings_eq_of_inj_lem_26 hbO (h_step_hyp_26668.continuous.mul hθ.1.continuous) hθ.2.1.mul_left
    have matrixLinearDef_988 : Integrable S := integrable_finsetSum _ fun j _ =>
      polynomial_rings_eq_of_inj_lem_26 (h_step_hyp_29192 j) ((hc j).1.mul hθ.1.continuous) (hc j).2.mul_right
    have h_step_hyp_49034 : Integrable (fun y => ∑ j, (Real.exp (-h_step_hyp_12094 y) • h_step_hyp_12238 y) j * derivDef_8 θ y (convexMeasureDef_898 j)) :=
      integrable_finsetSum _ fun j _ => by
        obtain ⟨h1, h2, -, -⟩ := cont_eq_lem_66 hF hθ.1 hθ.2.1 (convexMeasureDef_898 j)
        have hg : Continuous (fun y => ((Real.exp (-h_step_hyp_12094 y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)
        refine (polynomial_rings_eq_of_inj_lem_26 (g := fun y => ((Real.exp (-h_step_hyp_12094 y) : ℝ) : ℂ) * derivDef_8 θ y (convexMeasureDef_898 j)) (h_step_hyp_3146 j)
          (hg.mul h1) h2.mul_left).congr (ae_of_all _ fun y => ?_)
        simp only
        rw [Pi.smul_apply, Complex.real_smul]
        ring
    simp_rw [h_step_hyp_54822]
    rw [integral_add val_fld_2604 matrixLinearDef_988]
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hO.measurableSet] at core_arithmetic_exists_lem_828
    simp only [hP, hQ] at core_arithmetic_exists_lem_828
    rw [integral_add h_step_hyp_49034 matrixLinearDef_988] at core_arithmetic_exists_lem_828
    linear_combination core_arithmetic_exists_lem_828
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ y, R < ‖y‖ → h_step_hyp_12238 y = 0 ∧ mvpolyPolyDef_504 y = 0 ∧ ∀ j k, γ j k y = 0 := by
    intro y hy
    have h := hout y (h_step_hyp_974 y hy)
    refine ⟨?_, ?_, fun j k => ?_⟩
    · simp [h_step_hyp_15450, h_step_hyp_42166, h.1]
    · have h3 : h_step_hyp_43366 y = 0 := by simp [h_step_hyp_42166, h.1]
      simp only [h_step_hyp_6268, h_step_hyp_13634,   h3, (h.2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp [h_step_hyp_11090, (h.2 _).2]
  have h_mem_hyp_1406 : ∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0 := by
    intro y hy j k
    have h := core_arithmetic_prop_lem_2620 y (subset_tsupport _ (Function.mem_support.2 hy))
    simp [h_step_hyp_11090, (h.2 _).2]
  have hW' := hW n h_step_hyp_12094 τ h_step_hyp_12238 mvpolyPolyDef_504 γ R hφt h_mem_hyp_4058 h_le_hyp_8702 hαt hbt hγ supp_coeff_le_of_mvpoly_poly_lem_80 h_mem_hyp_1406 h_step_hyp_38332 h_step_hyp_42360
  have heq : ∀ y, defect τ h_step_hyp_12094 y (h_step_hyp_12238 y) (mvpolyPolyDef_504 y) = defect τ φ y (α y) (b y) := by
    intro y
    by_cases hy : y ∈ tsupport τ
    · obtain ⟨h1, h2⟩ := core_arithmetic_prop_lem_2620 y hy
      have h_mem_hyp_2612 : y ∈ O := h_step_hyp_63080 hy
      have ha : h_step_hyp_12238 y = α y := by simp [h_step_hyp_15450, h_step_hyp_42166, h1, h_step_hyp_35226, indicator_of_mem h_mem_hyp_2612]
      have hb' : mvpolyPolyDef_504 y = b y := by
        have h3 : h_step_hyp_43366 y = 1 := by simp [h_step_hyp_42166, h1]
        simp only [h_step_hyp_6268, h_step_hyp_13634, h3, (h2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, h_step_hyp_46298, indicator_of_mem h_mem_hyp_2612]
      rw [ha, hb']
      have h_ne_zero_hyp_1002 : y ∈ tsupport ζ := subset_tsupport _ (by simp [h1])
      exact (hS.prop_fld_568 n τ τ h_step_hyp_12094 φ y (α y) (b y)).1 EventuallyEq.rfl (h_supp_mem_hyp_24 y h_ne_zero_hyp_1002)
    · rw [(hS.prop_fld_568 n τ τ h_step_hyp_12094 h_step_hyp_12094 y (h_step_hyp_12238 y) (mvpolyPolyDef_504 y)).2 hy,
        (hS.prop_fld_568 n τ τ φ φ y (α y) (b y)).2 hy]
  simp only [heq] at hW'
  have h0 : ∀ y ∉ O, defect τ φ y (α y) (b y) = 0 := fun y hy =>
    (hS.prop_fld_568 n τ τ φ φ y (α y) (b y)).2 fun h => hy (h_step_hyp_63080 h)
  refine ⟨hW'.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact hW'.2

end ConvexMeasureNs1632


theorem ConvexMeasureNs1632 : IsCoreArithmeticEqPred1366 := by
  exact Arithmetic2.MilnorWood.CoreArithmeticNs144.ConvexMeasureNs1632.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
