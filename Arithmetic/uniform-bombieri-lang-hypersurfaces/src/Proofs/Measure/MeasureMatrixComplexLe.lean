import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureMatrixNs19

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma aux_sym_6697 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun i _ => by positivity

private lemma aux_eq_lem_2454 (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma complex_eq_lem_290 (y : AuxStruct22 N) : star y ⬝ᵥ y = (aux_sym_1914 y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, aux_sym_1914, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_le_lem_191 (u : AuxStruct22 N) : ‖u‖ ^ 2 ≤ aux_sym_1914 u := by
  have h : ‖u‖ ≤ Real.sqrt (aux_sym_1914 u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 u) ^ 2 := by gcongr
    _ = aux_sym_1914 u := Real.sq_sqrt (aux_sym_6697 u)

private lemma deriv_norm_le_lem_9 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) :
    |aux_sym_3547 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 / 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  unfold aux_sym_3547
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma eq_of_nhds_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : aux_sym_3547 f y v = aux_sym_3547 g y v := by
  unfold aux_sym_3547
  rw [h.fderiv.fderiv_eq]

private lemma aux_lem_3411 {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma eq_of_complex_lem_701 (hL : matrixComplexAnalyticDef_2) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ≠ 0)
    (V : AuxStruct22 N) (a : ℂ) : aux_sym_3547 φ y (V + a • y) = aux_sym_3547 φ y V := by
  let g : ℂ × AuxStruct22 N → AuxStruct22 N := fun p => (1 + p.1) • p.2
  have hg : HasFDerivAt g ((1 + (0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ (AuxStruct22 N) +
      (ContinuousLinearMap.fst ℂ ℂ (AuxStruct22 N)).smulRight y) ((0 : ℂ), y) :=
    ((hasFDerivAt_const (1 : ℂ) ((0 : ℂ), y)).add hasFDerivAt_fst).smul hasFDerivAt_snd |>.congr_fderiv
      (by ext <;> simp)
  have hga : AnalyticAt ℂ g ((0 : ℂ), y) := (analyticAt_const.add analyticAt_fst).smul analyticAt_snd
  have heq : φ ∘ g =ᶠ[𝓝 ((0 : ℂ), y)] φ ∘ Prod.snd := by
    have hc : Continuous fun p : ℂ × AuxStruct22 N => 1 + p.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + ((0 : ℂ), y).1 ≠ 0)] with p hp
    exact hφ.2 _ _ hp
  have hgy : g ((0 : ℂ), y) = y := by simp [g]
  have h1 := hL.2.1 (ℂ × AuxStruct22 N) (AuxStruct22 N) φ g ((0 : ℂ), y) (a, V) (by rw [hgy]; exact aux_lem_3411 hφ hy) hga
  have h2 := hL.2.1 (ℂ × AuxStruct22 N) (AuxStruct22 N) φ Prod.snd ((0 : ℂ), y) (a, V) (aux_lem_3411 hφ hy)
    analyticAt_snd
  rw [eq_of_nhds_lem_4 heq, h2, hg.fderiv, hgy] at h1
  simpa [fderiv_snd] using h1.symm

private lemma eq_of_complex_lem_301 (hL : matrixComplexAnalyticDef_2) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : AuxStruct22 N) : aux_sym_3547 φ (c • y) (c • V) = aux_sym_3547 φ y V := by
  have hcomp : φ ∘ (fun z : AuxStruct22 N => c • z) = φ := funext fun z => hφ.2 c z hc
  have hd : HasFDerivAt (fun z : AuxStruct22 N => c • z) (c • ContinuousLinearMap.id ℂ (AuxStruct22 N)) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hL.2.1 (AuxStruct22 N) (AuxStruct22 N) φ (fun z => c • z) y V
    (aux_lem_3411 hφ (smul_ne_zero hc hy)) (by fun_prop)
  rw [hcomp, hd.fderiv] at h
  simpa using h.symm

private lemma eq_of_matrix_complex_lem_66 {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {y : AuxStruct22 N}
    (h_step_54427 : M.mulVec y = 0) (V : AuxStruct22 N) (a : ℂ) : aux_sym_1413 M (V + a • y) = aux_sym_1413 M V := by
  have h1 : Matrix.vecMul (star y) M = 0 := by
    have := congrArg star h_step_54427
    rwa [Matrix.star_mulVec, hM.eq, star_zero] at this
  unfold aux_sym_1413
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, h_step_54427, smul_zero, add_zero, star_add, add_dotProduct, star_smul,
    smul_dotProduct, Matrix.dotProduct_mulVec (star y) M V, h1, zero_dotProduct, smul_zero, add_zero]

private lemma norm_eq_of_matrix_complex_lem_2 (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (V : AuxStruct22 N) :
    aux_sym_1413 M (c • V) = ‖c‖ ^ 2 * aux_sym_1413 M V := by
  unfold aux_sym_1413
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma eq_of_matrix_complex_lem_77 (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (V : AuxStruct22 N) :
    aux_sym_1413 (r • M) V = r * aux_sym_1413 M V := by
  unfold aux_sym_1413
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma matrix_eq_of_complex_lem (C : aux_sym_1527 N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) {c : ℂ} (hc : c ≠ 0)
    (V : AuxStruct22 N) : aux_sym_1413 (Matrix.of (C.aux_sym_3533 (c • y))) (c • V) = aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V := by
  rw [norm_eq_of_matrix_complex_lem_2, (C.aux_sym_2840.2.1 y hy).2.2 c hc]
  change _ = aux_sym_1413 ((‖c‖ ^ 2 : ℝ) • Matrix.of (C.aux_sym_3533 (c • y))) V
  rw [eq_of_matrix_complex_lem_77]

private lemma aux_le_lem_10456 (M : Matrix (Fin N) (Fin N) ℂ) (u : AuxStruct22 N) :
    |aux_sym_1413 M u| ≤ (∑ i, ∑ j, ‖M i j‖) * aux_sym_1914 u := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  calc |aux_sym_1413 M u| ≤ ‖star u ⬝ᵥ M.mulVec u‖ := Complex.abs_re_le_norm _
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
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_lem_191 u) hs

theorem eq_of_complex_lem_625 (hL : matrixComplexAnalyticDef_2) (h_step_28269 : sum_aux_7) (C : aux_sym_1527 N n) (δ : ℝ) {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (V : AuxStruct22 N) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    C.aux_sym_198 δ φ (c • y) (c • V + a • y) = C.aux_sym_198 δ φ y V := by
  have hy0 : y ≠ 0 := hy.1
  have aux_sym_9141 : c • V + a • y = c • (V + (a / c) • y) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ a hc]
  have hK := C.aux_sym_2840.2.1 y hy
  unfold aux_sym_1527.aux_sym_198
  rw [(((h_step_28269 N 0).2 y hy0).2 V).2.2.2 c a hc, aux_sym_9141, matrix_eq_of_complex_lem C hy hc, eq_of_matrix_complex_lem_66 hK.1.1 hK.2.1,
    eq_of_complex_lem_301 hL hφ hy0 hc, eq_of_complex_lem_701 hL hφ hy0]

private lemma matrix_eq_lem_303 (hL : matrixComplexAnalyticDef_2) (h_step_28269 : sum_aux_7) (h_step_41740 : complexDef_582) (C : aux_sym_1527 N n)
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (V : AuxStruct22 N) :
    ∃ y₀ ∈ {x ∈ C.aux_sym_8060 | aux_sym_1914 x = 1}, ∃ u : AuxStruct22 N, aux_sym_1914 u = aux_decl_566 y V ∧ φ y = φ y₀ ∧
      aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V = aux_sym_1413 (Matrix.of (C.aux_sym_3533 y₀)) u ∧ aux_sym_3547 φ y V = aux_sym_3547 φ y₀ u := by
  have hy0 : y ≠ 0 := hy.1
  have hpos := aux_lt_lem_788 hy0
  obtain ⟨r, h_step_54435, aux_sym_4352⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = aux_sym_1914 y :=
    ⟨Real.sqrt (aux_sym_1914 y), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast h_step_54435.ne'
  have h_step_44236 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc
  have hnc : (aux_sym_1914 y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y₀ := (r : ℂ)⁻¹ • y with h_step_51035
  have h_step_17688 : y = (r : ℂ) • y₀ := by rw [h_step_51035, smul_smul, mul_inv_cancel₀ hrc, one_smul]
  set t : ℂ := (star y ⬝ᵥ V) / (aux_sym_1914 y : ℂ)
  set W := V - t • y with h_step_33335
  have hW : star y ⬝ᵥ W = 0 := by
    rw [h_step_33335, dotProduct_sub, dotProduct_smul, complex_eq_lem_290, smul_eq_mul, div_mul_cancel₀ _ hnc, sub_self]
  have hVW : V = W + t • y := by rw [h_step_33335, sub_add_cancel]
  have h_step_38784 : aux_decl_566 y V = aux_sym_1914 W / aux_sym_1914 y := by
    have h := (((h_step_28269 N 0).2 y hy0).2 W).2.2.2 1 t one_ne_zero
    rw [one_smul, one_smul, ← hVW] at h
    rw [h]; unfold aux_decl_566; rw [hW, norm_zero]; field_simp; ring
  have hy₀ : y₀ ∈ C.aux_sym_8060 := (((h_step_41740 N n C.toPair.toCone).2.2 y hy).1 _ h_step_44236).1
  have hK := C.aux_sym_2840.2.1 y hy
  have hWr : W = (r : ℂ) • ((r : ℂ)⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hnr : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h_step_54435.le, inv_pow]
  refine ⟨y₀, ⟨hy₀, ?_⟩, (r : ℂ)⁻¹ • W, ?_, (hφ.2 _ y h_step_44236).symm, ?_, ?_⟩
  · rw [h_step_51035, aux_eq_lem_2454, hnr, aux_sym_4352, inv_mul_cancel₀ hpos.ne']
  · rw [aux_eq_lem_2454, hnr, aux_sym_4352, h_step_38784, div_eq_inv_mul]
  · rw [hVW, eq_of_matrix_complex_lem_66 hK.1.1 hK.2.1 W t]
    conv_lhs => rw [hWr, h_step_17688]
    exact matrix_eq_of_complex_lem C hy₀ hrc _
  · rw [hVW, eq_of_complex_lem_701 hL hφ hy0 W t]
    conv_lhs => rw [hWr, h_step_17688]
    exact eq_of_complex_lem_301 hL hφ hy₀.1 hrc _

theorem aux_sym_385 (hL : matrixComplexAnalyticDef_2) (h_step_28269 : sum_aux_7) (h_step_41740 : complexDef_582) (C : aux_sym_1527 N n)
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) : ∃ b, ∀ y ∈ C.aux_sym_8060, |φ y| ≤ b ∧ ∀ V,
      |aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V| ≤ b * aux_decl_566 y V ∧ |aux_sym_3547 φ y V| ≤ b * aux_decl_566 y V := by
  set S := {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1}
  have hS : IsCompact S := (h_step_41740 N n C.toPair.toCone).1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hy.1.1
  obtain ⟨b₁, hb₁⟩ := hS.exists_bound_of_continuousOn (hφ.1.continuousOn.mono hS0)
  have hφ2 : ContDiffOn ℝ 2 φ {0}ᶜ := hφ.1.of_le (by simp)
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton).1 hφ2).2.2.continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  obtain ⟨b₂, hb₂⟩ := hS.exists_bound_of_continuousOn (hD.mono hS0)
  have hKc : ContinuousOn C.aux_sym_3533 S := C.aux_sym_2840.1.mono fun y hy => hy.1
  have hK : ContinuousOn (fun y => ∑ i, ∑ j, ‖C.aux_sym_3533 y i j‖) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hKc)).norm
  obtain ⟨b₃, h_step_49465⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨max b₁ (max (b₂ / 2) b₃), fun y hy => ⟨?_, fun V => ?_⟩⟩
  · obtain ⟨y₀, hy₀, u, -, h_step_9063, -, -⟩ := matrix_eq_lem_303 hL h_step_28269 h_step_41740 C hφ hy 0
    rw [h_step_9063, ← Real.norm_eq_abs]
    exact (hb₁ y₀ hy₀).trans (le_max_left _ _)
  · obtain ⟨y₀, hy₀, u, hu, -, hq, hl⟩ := matrix_eq_lem_303 hL h_step_28269 h_step_41740 C hφ hy V
    have hf : 0 ≤ aux_decl_566 y V := hu ▸ aux_sym_6697 u
    have h_step_7677 : ∑ i, ∑ j, ‖C.aux_sym_3533 y₀ i j‖ ≤ b₃ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h_step_49465 y₀ hy₀)
    have h_step_34451 := hb₂ y₀ hy₀
    have hsq := norm_le_lem_191 u
    rw [← hu] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [hq]
      calc |aux_sym_1413 (Matrix.of (C.aux_sym_3533 y₀)) u| ≤ (∑ i, ∑ j, ‖C.aux_sym_3533 y₀ i j‖) * aux_sym_1914 u := aux_le_lem_10456 _ _
        _ ≤ b₃ * aux_sym_1914 u := mul_le_mul_of_nonneg_right h_step_7677 hf
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf
    · rw [hl]
      calc |aux_sym_3547 φ y₀ u| ≤ ‖fderiv ℝ (fderiv ℝ φ) y₀‖ * ‖u‖ ^ 2 / 2 := deriv_norm_le_lem_9 _ _ _
        _ ≤ b₂ / 2 * aux_sym_1914 u := by
            have := mul_le_mul h_step_34451 hsq (sq_nonneg _) ((norm_nonneg _).trans h_step_34451)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureMatrixNs19
