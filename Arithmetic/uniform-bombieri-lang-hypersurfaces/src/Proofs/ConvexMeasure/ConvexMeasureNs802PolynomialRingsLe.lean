import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs802

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private lemma polynomial_rings_le_lem_1180 (v : Space2 N) : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun i _ => by positivity

private lemma norm_le_lem_182 (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma core_arithmetic_ne_zero_lem_284 (y : Space2 N) : star y ⬝ᵥ y = (matrixNormSumDef y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, matrixNormSumDef, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma sqrt_norm_le_lem_6 (u : Space2 N) : ‖u‖ ^ 2 ≤ matrixNormSumDef u := by
  have h : ‖u‖ ≤ Real.sqrt (matrixNormSumDef u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef u) ^ 2 := by gcongr
    _ = matrixNormSumDef u := Real.sq_sqrt (polynomial_rings_le_lem_1180 u)

private lemma deriv_norm_abs_le_lem_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) :
    |derivDef_60 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 / 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  unfold derivDef_60
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma complex_analytic_eq_lem_344 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : derivDef_60 f y v = derivDef_60 g y v := by
  unfold derivDef_60
  rw [h.fderiv.fderiv_eq]

private lemma convex_measure_prop_lem_174 {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma convex_measure_eq_lem_4798 (hL : IsMatrixExistsPred148) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ≠ 0)
    (V : Space2 N) (a : ℂ) : derivDef_60 φ y (V + a • y) = derivDef_60 φ y V := by
  let g : ℂ × Space2 N → Space2 N := fun p => (1 + p.1) • p.2
  have hg : HasFDerivAt g ((1 + (0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ (Space2 N) +
      (ContinuousLinearMap.fst ℂ ℂ (Space2 N)).smulRight y) ((0 : ℂ), y) :=
    ((hasFDerivAt_const (1 : ℂ) ((0 : ℂ), y)).add hasFDerivAt_fst).smul hasFDerivAt_snd |>.congr_fderiv
      (by ext <;> simp)
  have hga : AnalyticAt ℂ g ((0 : ℂ), y) := (analyticAt_const.add analyticAt_fst).smul analyticAt_snd
  have heq : φ ∘ g =ᶠ[𝓝 ((0 : ℂ), y)] φ ∘ Prod.snd := by
    have hc : Continuous fun p : ℂ × Space2 N => 1 + p.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + ((0 : ℂ), y).1 ≠ 0)] with p hp
    exact hφ.2 _ _ hp
  have hgy : g ((0 : ℂ), y) = y := by simp [g]
  have h1 := hL.2.1 (ℂ × Space2 N) (Space2 N) φ g ((0 : ℂ), y) (a, V) (by rw [hgy]; exact convex_measure_prop_lem_174 hφ hy) hga
  have h2 := hL.2.1 (ℂ × Space2 N) (Space2 N) φ Prod.snd ((0 : ℂ), y) (a, V) (convex_measure_prop_lem_174 hφ hy)
    analyticAt_snd
  rw [complex_analytic_eq_lem_344 heq, h2, hg.fderiv, hgy] at h1
  simpa [fderiv_snd] using h1.symm

private lemma convex_measure_eq_lem_2180 (hL : IsMatrixExistsPred148) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : Space2 N) : derivDef_60 φ (c • y) (c • V) = derivDef_60 φ y V := by
  have hcomp : φ ∘ (fun z : Space2 N => c • z) = φ := funext fun z => hφ.2 c z hc
  have hd : HasFDerivAt (fun z : Space2 N => c • z) (c • ContinuousLinearMap.id ℂ (Space2 N)) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hL.2.1 (Space2 N) (Space2 N) φ (fun z => c • z) y V
    (convex_measure_prop_lem_174 hφ (smul_ne_zero hc hy)) (by fun_prop)
  rw [hcomp, hd.fderiv] at h
  simpa using h.symm

private lemma convex_measure_eq_of_matrix_lem_44 {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {y : Space2 N}
    (h_step_hyp_61512 : M.mulVec y = 0) (V : Space2 N) (a : ℂ) : convexMeasureDef_116 M (V + a • y) = convexMeasureDef_116 M V := by
  have h1 : Matrix.vecMul (star y) M = 0 := by
    have := congrArg star h_step_hyp_61512
    rwa [Matrix.star_mulVec, hM.eq, star_zero] at this
  unfold convexMeasureDef_116
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, h_step_hyp_61512, smul_zero, add_zero, star_add, add_dotProduct, star_smul,
    smul_dotProduct, Matrix.dotProduct_mulVec (star y) M V, h1, zero_dotProduct, smul_zero, add_zero]

private lemma norm_eq_of_matrix_lem_16 (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (V : Space2 N) :
    convexMeasureDef_116 M (c • V) = ‖c‖ ^ 2 * convexMeasureDef_116 M V := by
  unfold convexMeasureDef_116
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma convex_measure_eq_of_matrix_lem_48 (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (V : Space2 N) :
    convexMeasureDef_116 (r • M) V = r * convexMeasureDef_116 M V := by
  unfold convexMeasureDef_116
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma matrix_eq_lem_238 (C : MatrixLinearClassesNs N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) {c : ℂ} (hc : c ≠ 0)
    (V : Space2 N) : convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem (c • y))) (c • V) = convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V := by
  rw [norm_eq_of_matrix_lem_16, (C.artin_galois_prop_lem_800.2.1 y hy).2.2 c hc]
  change _ = convexMeasureDef_116 ((‖c‖ ^ 2 : ℝ) • Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem (c • y))) V
  rw [convex_measure_eq_of_matrix_lem_48]

private lemma norm_abs_le_of_matrix_lem_6 (M : Matrix (Fin N) (Fin N) ℂ) (u : Space2 N) :
    |convexMeasureDef_116 M u| ≤ (∑ i, ∑ j, ‖M i j‖) * matrixNormSumDef u := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  calc |convexMeasureDef_116 M u| ≤ ‖star u ⬝ᵥ M.mulVec u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖u‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 := norm_le_pi_norm u i
        have h2 := norm_le_pi_norm u j
        have h3 : ‖u i‖ * ‖u j‖ ≤ ‖u‖ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg (u i), norm_nonneg (u j), norm_nonneg (M i j)]
    _ = (∑ i, ∑ j, ‖M i j‖) * ‖u‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_norm_le_lem_6 u) hs

theorem convex_measure_eq_lem_4334 (hL : IsMatrixExistsPred148) (h_eq_hyp_4872 : CoreArithmeticStruct482) (C : MatrixLinearClassesNs N n) (δ : ℝ) {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (V : Space2 N) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    C.sum_eq_lem_32 δ φ (c • y) (c • V + a • y) = C.sum_eq_lem_32 δ φ y V := by
  have hy0 : y ≠ 0 := hy.1
  have polynomial_rings_le_lem_1622 : c • V + a • y = c • (V + (a / c) • y) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ a hc]
  have hK := C.artin_galois_prop_lem_800.2.1 y hy
  unfold MatrixLinearClassesNs.sum_eq_lem_32
  rw [(((h_eq_hyp_4872 N 0).2 y hy0).2 V).2.2.2 c a hc, polynomial_rings_le_lem_1622, matrix_eq_lem_238 C hy hc, convex_measure_eq_of_matrix_lem_44 hK.1.1 hK.2.1,
    convex_measure_eq_lem_2180 hL hφ hy0 hc, convex_measure_eq_lem_4798 hL hφ hy0]

private lemma matrix_eq_of_abs_lem_6 (hL : IsMatrixExistsPred148) (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (C : MatrixLinearClassesNs N n)
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (V : Space2 N) :
    ∃ y₀ ∈ {x ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef x = 1}, ∃ u : Space2 N, matrixNormSumDef u = matrixNormDef y V ∧ φ y = φ y₀ ∧
      convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V = convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y₀)) u ∧ derivDef_60 φ y V = derivDef_60 φ y₀ u := by
  have hy0 : y ≠ 0 := hy.1
  have hpos := tensor_liouville_lt_lem_26 hy0
  obtain ⟨r, h_finrank_lt_hyp_28, norm_le_lem_480⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = matrixNormSumDef y :=
    ⟨Real.sqrt (matrixNormSumDef y), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast h_finrank_lt_hyp_28.ne'
  have h_ne_zero_hyp_1614 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc
  have hnc : (matrixNormSumDef y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y₀ := (r : ℂ)⁻¹ • y with h_step_hyp_57662
  have h_step_hyp_19990 : y = (r : ℂ) • y₀ := by rw [h_step_hyp_57662, smul_smul, mul_inv_cancel₀ hrc, one_smul]
  set t : ℂ := (star y ⬝ᵥ V) / (matrixNormSumDef y : ℂ)
  set W := V - t • y with h_eq_hyp_5796
  have hW : star y ⬝ᵥ W = 0 := by
    rw [h_eq_hyp_5796, dotProduct_sub, dotProduct_smul, core_arithmetic_ne_zero_lem_284, smul_eq_mul, div_mul_cancel₀ _ hnc, sub_self]
  have hVW : V = W + t • y := by rw [h_eq_hyp_5796, sub_add_cancel]
  have h_step_hyp_43902 : matrixNormDef y V = matrixNormSumDef W / matrixNormSumDef y := by
    have h := (((h_eq_hyp_4872 N 0).2 y hy0).2 W).2.2.2 1 t one_ne_zero
    rw [one_smul, one_smul, ← hVW] at h
    rw [h]; unfold matrixNormDef; rw [hW, norm_zero]; field_simp; ring
  have hy₀ : y₀ ∈ C.matrix_linear_nonempty_lem_12 := (((h_step_hyp_47220 N n C.toPair.toCone).2.2 y hy).1 _ h_ne_zero_hyp_1614).1
  have hK := C.artin_galois_prop_lem_800.2.1 y hy
  have hWr : W = (r : ℂ) • ((r : ℂ)⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hnr : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h_finrank_lt_hyp_28.le, inv_pow]
  refine ⟨y₀, ⟨hy₀, ?_⟩, (r : ℂ)⁻¹ • W, ?_, (hφ.2 _ y h_ne_zero_hyp_1614).symm, ?_, ?_⟩
  · rw [h_step_hyp_57662, norm_le_lem_182, hnr, norm_le_lem_480, inv_mul_cancel₀ hpos.ne']
  · rw [norm_le_lem_182, hnr, norm_le_lem_480, h_step_hyp_43902, div_eq_inv_mul]
  · rw [hVW, convex_measure_eq_of_matrix_lem_44 hK.1.1 hK.2.1 W t]
    conv_lhs => rw [hWr, h_step_hyp_19990]
    exact matrix_eq_lem_238 C hy₀ hrc _
  · rw [hVW, convex_measure_eq_lem_4798 hL hφ hy0 W t]
    conv_lhs => rw [hWr, h_step_hyp_19990]
    exact convex_measure_eq_lem_2180 hL hφ hy₀.1 hrc _

theorem witt_subspace_exists_lem_6 (hL : IsMatrixExistsPred148) (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (C : MatrixLinearClassesNs N n)
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) : ∃ b, ∀ y ∈ C.matrix_linear_nonempty_lem_12, |φ y| ≤ b ∧ ∀ V,
      |convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V| ≤ b * matrixNormDef y V ∧ |derivDef_60 φ y V| ≤ b * matrixNormDef y V := by
  set S := {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1}
  have hS : IsCompact S := (h_step_hyp_47220 N n C.toPair.toCone).1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hy.1.1
  obtain ⟨b₁, hb₁⟩ := hS.exists_bound_of_continuousOn (hφ.1.continuousOn.mono hS0)
  have hφ2 : ContDiffOn ℝ 2 φ {0}ᶜ := hφ.1.of_le (by simp)
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton).1 hφ2).2.2.continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  obtain ⟨b₂, hb₂⟩ := hS.exists_bound_of_continuousOn (hD.mono hS0)
  have hKc : ContinuousOn C.matrix_linear_dvd_of_ideal_prime_lem S := C.artin_galois_prop_lem_800.1.mono fun y hy => hy.1
  have hK : ContinuousOn (fun y => ∑ i, ∑ j, ‖C.matrix_linear_dvd_of_ideal_prime_lem y i j‖) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hKc)).norm
  obtain ⟨b₃, h_ideal_exists_hyp⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨max b₁ (max (b₂ / 2) b₃), fun y hy => ⟨?_, fun V => ?_⟩⟩
  · obtain ⟨y₀, hy₀, u, -, h_step_hyp_10300, -, -⟩ := matrix_eq_of_abs_lem_6 hL h_eq_hyp_4872 h_step_hyp_47220 C hφ hy 0
    rw [h_step_hyp_10300, ← Real.norm_eq_abs]
    exact (hb₁ y₀ hy₀).trans (le_max_left _ _)
  · obtain ⟨y₀, hy₀, u, hu, -, hq, hl⟩ := matrix_eq_of_abs_lem_6 hL h_eq_hyp_4872 h_step_hyp_47220 C hφ hy V
    have hf : 0 ≤ matrixNormDef y V := hu ▸ polynomial_rings_le_lem_1180 u
    have h_norm_sum_le_hyp : ∑ i, ∑ j, ‖C.matrix_linear_dvd_of_ideal_prime_lem y₀ i j‖ ≤ b₃ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h_ideal_exists_hyp y₀ hy₀)
    have h_eq_hyp_5992 := hb₂ y₀ hy₀
    have hsq := sqrt_norm_le_lem_6 u
    rw [← hu] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [hq]
      calc |convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y₀)) u| ≤ (∑ i, ∑ j, ‖C.matrix_linear_dvd_of_ideal_prime_lem y₀ i j‖) * matrixNormSumDef u := norm_abs_le_of_matrix_lem_6 _ _
        _ ≤ b₃ * matrixNormSumDef u := mul_le_mul_of_nonneg_right h_norm_sum_le_hyp hf
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf
    · rw [hl]
      calc |derivDef_60 φ y₀ u| ≤ ‖fderiv ℝ (fderiv ℝ φ) y₀‖ * ‖u‖ ^ 2 / 2 := deriv_norm_abs_le_lem_6 _ _ _
        _ ≤ b₂ / 2 * matrixNormSumDef u := by
            have := mul_le_mul h_eq_hyp_5992 hsq (sq_nonneg _) ((norm_nonneg _).trans h_eq_hyp_5992)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf

end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs802
