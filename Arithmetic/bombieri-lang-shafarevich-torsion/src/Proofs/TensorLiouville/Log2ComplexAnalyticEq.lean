import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex WithLp
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private lemma complex_analytic_eq_lem_344 {f g : Space2 N → ℝ} {y : Space2 N} (h : f =ᶠ[𝓝 y] g) (v : Space2 N) :
    derivDef_60 f y v = derivDef_60 g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  simp only [derivDef_60, h'.fderiv_eq]

private lemma matrix_linear_eq_lem_13148 {f g : Space2 N → ℝ} {y : Space2 N} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : Space2 N) : derivDef_60 (fun z => f z + g z) y v = derivDef_60 f y v + derivDef_60 g y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z :=
    (hf1.and hg1).mono fun z hz => fderiv_add hz.1 hz.2
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv
  simp only [derivDef_60, h.fderiv_eq, e, FunLike.coe_add, Pi.add_apply]
  ring

private lemma matrix_linear_eq_lem_3230 {f : Space2 N → ℝ} {y : Space2 N} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : Space2 N) :
    derivDef_60 (fun z => a * f z) y v = a * derivDef_60 f y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => a * f z) =ᶠ[𝓝 y] fun z => a • fderiv ℝ f z :=
    hf1.mono fun z hz => fderiv_const_mul hz a
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => a • fderiv ℝ f z) y = a • fderiv ℝ (fderiv ℝ f) y :=
    (hf2.hasFDerivAt.const_smul a).fderiv
  simp only [derivDef_60, h.fderiv_eq, e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma tensor_liouville_eq_lem_874 (f : Space2 N → ℝ) (y : Space2 N) (a : ℝ) (v : Space2 N) :
    derivDef_60 (fun z => f z + a) y v = derivDef_60 f y v := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun x => fderiv_add_const a
  simp only [derivDef_60, h]

private def normDef_10 (y z : Space2 N) : ℝ :=
  1 - ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 / (‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2)

private lemma euclid_norm_eq_lem_4 (z : Space2 N) : matrixNormSumDef z = ‖toLp 2 z‖ ^ 2 := by
  simp [matrixNormSumDef, EuclideanSpace.norm_sq_eq]

private lemma norm_le_lem_182 (c : ℂ) (z : Space2 N) : matrixNormSumDef (c • z) = ‖c‖ ^ 2 * matrixNormSumDef z := by
  simp [matrixNormSumDef, mul_pow, Finset.mul_sum]

private lemma norm_ne_zero_lem_36 (y z : Space2 N) {c : ℂ} (hc : c ≠ 0) : normDef_10 y (c • z) = normDef_10 y z := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  simp only [normDef_10, toLp_smul, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_assoc]
  rw [mul_div_mul_left _ _ hc']

private lemma tensor_liouville_ne_zero_lem_36 {y : Space2 N} (hy : y ≠ 0) : normDef_10 y y = 0 := by
  have hY : toLp 2 y ≠ 0 := by simpa using hy
  have h : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hn : ‖inner ℂ (toLp 2 y) (toLp 2 y)‖ = ‖toLp 2 y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [normDef_10, hn, show (‖toLp 2 y‖ ^ 2) ^ 2 = ‖toLp 2 y‖ ^ 2 * ‖toLp 2 y‖ ^ 2 by ring,
    div_self (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 h)), sub_self]

private lemma tensor_liouville_le_lem_34 (y z : Space2 N) : 0 ≤ normDef_10 y z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 y) (toLp 2 z)
  have h2 : ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 ≤ ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [normDef_10, sub_nonneg]
  exact div_le_one_of_le₀ h2 (by positivity)

private lemma tensor_liouville_eq_zero_lem_82 (y : Space2 N) : ContDiffOn ℝ ∞ (normDef_10 y) {0}ᶜ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : normDef_10 (0 : Space2 N) = fun _ => 1 := by funext z; simp [normDef_10]
    rw [h0]
    exact contDiffOn_const
  have hY : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hy)
  have h1 : ContDiff ℝ ∞ (fun z : Space2 N => toLp 2 z) := PiLp.contDiff_toLp
  have h2 : ContDiff ℝ ∞ (fun z : Space2 N => inner ℂ (toLp 2 y) (toLp 2 z)) := contDiff_const.inner ℂ h1
  have h3 : ContDiff ℝ ∞ (fun z : Space2 N => ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2) := (contDiff_norm_sq ℂ).comp h2
  have h4 : ContDiff ℝ ∞ (fun z : Space2 N => ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2) :=
    ((contDiff_norm_sq ℂ).comp h1).mul contDiff_const
  refine contDiffOn_const.sub (h3.contDiffOn.div h4.contDiffOn fun z hz => ?_)
  have IsConvexMeasureExistsPred82 : ‖toLp 2 z‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hz)
  positivity

private lemma norm_ne_zero_lem_48 {y z : Space2 N} (hy : y ≠ 0) (hz : normDef_10 y z ≤ 1 / 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • z - y‖ ^ 2 ≤ 2 * matrixNormSumDef y * normDef_10 y z := by
  set Y : EuclideanSpace ℂ (Fin N) := toLp 2 y with h_step_hyp_54166
  set Z : EuclideanSpace ℂ (Fin N) := toLp 2 z with h_step_hyp_32496
  set p := inner ℂ Y Z with h_step_hyp_13888
  have hY : 0 < ‖Y‖ := norm_pos_iff.2 (by simpa [h_step_hyp_54166] using hy)
  have hq : 1 / 2 ≤ ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) := by
    simp only [normDef_10] at hz; linarith
  have IsConvexMeasureExistsPred82 : 0 < ‖Z‖ := by
    rcases (norm_nonneg Z).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hP : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hp : p ≠ 0 := norm_pos_iff.1 hP
  set c : ℂ := ((‖Y‖ ^ 2 : ℝ) : ℂ) / p with h_step_hyp_53444
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (pow_pos hY 2).ne') hp
  refine ⟨c, hc, ?_⟩
  have hsup : ‖c • z - y‖ ≤ ‖c • Z - Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (c • Z - Y) i
    simpa [h_step_hyp_54166, h_step_hyp_32496] using this
  have h_norm_hyp_16 : ‖c‖ = ‖Y‖ ^ 2 / ‖p‖ := by
    rw [h_step_hyp_53444, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hY 2)]
  have hinner : RCLike.re (inner ℂ (c • Z) Y) = ‖Y‖ ^ 2 := by
    rw [inner_smul_left, ← inner_conj_symm, ← map_mul, h_step_hyp_53444, div_mul_cancel₀ _ hp]
    norm_cast
  have matrix_linear_eq_lem_5150 : ‖c • Z - Y‖ ^ 2 = ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner, norm_smul, h_norm_hyp_16]
    field_simp
    ring
  have h_step_hyp_41780 : matrixNormSumDef y = ‖Y‖ ^ 2 := euclid_norm_eq_lem_4 y
  rw [h_step_hyp_41780]
  set q := ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) with h_step_hyp_4582
  have hs : normDef_10 y z = 1 - q := rfl
  have polynomial_rings_eq_lem_774 : q ≤ 1 := by linarith [tensor_liouville_le_lem_34 y z]
  have h_mem_hyp_2086 : 0 < q := by linarith
  have h_eq_hyp_322 : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - q) / q := by
    rw [h_step_hyp_4582]
    field_simp
  have h_eq_hyp_1326 : ‖Y‖ ^ 2 * (1 - q) / q ≤ 2 * ‖Y‖ ^ 2 * (1 - q) := by
    rw [div_le_iff₀ h_mem_hyp_2086]
    have h1 : 0 ≤ ‖Y‖ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc ‖c • z - y‖ ^ 2 ≤ ‖c • Z - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsup 2
    _ = _ := matrix_linear_eq_lem_5150
    _ = _ := h_eq_hyp_322
    _ ≤ _ := h_eq_hyp_1326
    _ = _ := by rw [hs]

private lemma tensor_liouville_exists_lem_98 (hSup : IsCompactEventuallyPred2) (hMin : IsComplexAnalyticExistsPred10) (C : MatrixLinearClassesNs N n) (δ : ℝ) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (φ : ι → Space2 N → ℝ) : (∀ i ∈ s, C.IsMatrixLinearMemPred60 δ (φ i)) →
    ∀ η > 0, ∃ χ, C.IsMatrixLinearMemPred60 δ χ ∧ ∀ i ∈ s, ∀ z ∈ C.matrix_linear_nonempty_lem_12, χ z ≤ φ i z + η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ η _
    obtain ⟨c, hc⟩ := (hSup N n C δ hn).1
    exact ⟨_, hc, by simp⟩
  | insert a s ha ih =>
    intro hφ η hη
    obtain ⟨χ₀, hχ₀, hle⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (η / 2) (half_pos hη)
    have ha' := hφ a (Finset.mem_insert_self a s)
    obtain ⟨χ, hχ, h_step_hyp_4086⟩ :=
      hMin N n C δ χ₀ (φ a) (η / 2) hn (half_pos hη) hχ₀ ha'.1 fun z hz _ => ha'.2 z hz
    refine ⟨χ, hχ, fun i hi z hz => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · linarith [(h_step_hyp_4086 z hz).2]
    · linarith [(h_step_hyp_4086 z hz).1, hle i hi z hz]

private lemma tensor_liouville_lt_lem_26 {z : Space2 N} (hz : z ≠ 0) : 0 < matrixNormSumDef z := by
  rw [euclid_norm_eq_lem_4]
  have : toLp 2 z ≠ 0 := by simpa using hz
  positivity

theorem tensor_liouville_mem_lem_16 : IsCoreArithmeticEqPred2900 := by
  intro _ h_eq_hyp_4872 h_step_hyp_47220 formHeight hSup hMin N n C δ ψ y hn hψ hy polynomial_rings_le_of_mvpoly_poly_lem_152
  have hyp : y ∈ C.matrix_linear_nonempty_lem_12 := by
    obtain ⟨_, hF, -⟩ := hy
    exact hF.1
  have hy0 : y ≠ 0 := hyp.1
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ z ∈ C.matrix_linear_nonempty_lem_12, ∀ c : ℂ, c ≠ 0 → c • z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz c hc =>
    (((h_step_hyp_47220 N n C.toCone).2.2 z hz).1 c hc).1
  have hopen : ∀ z : Space2 N, z ≠ 0 → ({0}ᶜ : Set (Space2 N)) ∈ 𝓝 z := fun z hz =>
    isOpen_compl_singleton.mem_nhds hz
  obtain ⟨h_eq_hyp_66, val_fld_4128, hloc⟩ := (hSup N n C δ hn).2.2.2 ψ hψ {y} (Set.singleton_subset_iff.2 hyp)
    isCompact_singleton fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hy
  rw [nhdsSet_singleton, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ρ₁, h_le_hyp_12318, hloc⟩ := hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at polynomial_rings_le_of_mvpoly_poly_lem_152
  obtain ⟨ρ₂, h_le_hyp_13762, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152
  set ρ := min ρ₁ ρ₂ with hρ
  have h_lt_hyp_184 : 0 < ρ := lt_min h_le_hyp_12318 h_le_hyp_13762
  have hny : 0 < matrixNormSumDef y := tensor_liouville_lt_lem_26 hy0
  set r₂ := min (1 / 2) (ρ ^ 2 / (4 * matrixNormSumDef y)) with hr₂
  have h_lt_hyp_2192 : 0 < r₂ := lt_min (by norm_num) (by positivity)
  have h_le_hyp_3904 : r₂ ≤ 1 / 2 := min_le_left _ _
  set r₁ := r₂ / 2 with hr₁
  have h_lt_hyp_2092 : 0 < r₁ := by positivity
  have h_step_hyp_47996 : ∀ z ∈ C.matrix_linear_nonempty_lem_12, normDef_10 y z ≤ r₂ → ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ C.matrix_linear_nonempty_lem_12 ∧ dist (c • z) y < ρ := by
    intro z hz h_ne_zero_hyp_186
    obtain ⟨c, hc, hle⟩ := norm_ne_zero_lem_48 hy0 (h_ne_zero_hyp_186.trans h_le_hyp_3904)
    refine ⟨c, hc, nat_deg_eq_of_mvpoly_poly_lem_12 z hz c hc, ?_⟩
    rw [dist_eq_norm]
    have h1 : 2 * matrixNormSumDef y * normDef_10 y z ≤ ρ ^ 2 / 2 := by
      calc 2 * matrixNormSumDef y * normDef_10 y z ≤ 2 * matrixNormSumDef y * (ρ ^ 2 / (4 * matrixNormSumDef y)) := by
            gcongr; exact h_ne_zero_hyp_186.trans (min_le_right _ _)
        _ = ρ ^ 2 / 2 := by field_simp; ring
    nlinarith [norm_nonneg (c • z - y)]
  have h_step_hyp_33900 : IsMatrixLinearNeZeroPred2 (normDef_10 y) := ⟨tensor_liouville_eq_zero_lem_82 y, fun c z hc => norm_ne_zero_lem_36 y z hc⟩
  obtain ⟨abs_lt_lem_418, hbg⟩ := (formHeight N n C δ _ h_step_hyp_33900).2.1
  set σ := h_eq_hyp_66 / (|abs_lt_lem_418| + 1) with h_step_hyp_62168
  have hσ : 0 < σ := by positivity
  have h_step_hyp_2640 : σ ≤ h_eq_hyp_66 := div_le_self val_fld_4128.le (by linarith [abs_nonneg abs_lt_lem_418])
  have h_abs_le_hyp_254 : σ * |abs_lt_lem_418| ≤ h_eq_hyp_66 := by
    rw [h_step_hyp_62168, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg abs_lt_lem_418]
  set ε := σ * r₁ / 8 with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  obtain ⟨K, h_step_hyp_26958⟩ : ∃ K : Set (Space2 N), K = {z ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef z = 1} ∩ normDef_10 y ⁻¹' Icc r₁ r₂ :=
    ⟨_, rfl⟩
  have hK : IsCompact K := by
    have hK0 : IsCompact {z ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef z = 1} := (h_step_hyp_47220 N n C.toCone).1
    have hsub : {z ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef z = 1} ⊆ {0}ᶜ := fun z hz => hz.1.1
    have polynomial_rings_eq_lem_148 : IsClosed K := h_step_hyp_26958 ▸
      ((tensor_liouville_eq_zero_lem_82 y).continuousOn.mono hsub).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Icc
    exact hK0.of_isClosed_subset polynomial_rings_eq_lem_148 (h_step_hyp_26958 ▸ inter_subset_left)
  have hcov : ∀ z ∈ K, ∃ φ, C.IsMatrixLinearMemPred60 δ φ ∧ φ z < ψ z + ε := by
    intro z hz
    rw [h_step_hyp_26958] at hz
    obtain ⟨c, hc, hcz, hdist⟩ := h_step_hyp_47996 z hz.1.1 hz.2.2
    obtain ⟨φ, hφ, hlt⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 (hdist.trans_le (min_le_right _ _)) hcz ε hε
    refine ⟨φ, hφ, ?_⟩
    rwa [hφ.1.2 c z hc, hψ.2 c z hc] at hlt
  choose! Φ hΦ h_step_hyp_38238 using hcov
  obtain ⟨t, cardSumDef_10, h_step_hyp_13734⟩ := hK.elim_nhds_subcover (fun z => {w | Φ z w < ψ w + ε}) fun z hz => by
    have h_step_hyp_21172 : z ≠ 0 := by rw [h_step_hyp_26958] at hz; exact hz.1.1.1
    have h1 : ContinuousAt (Φ z) z := (hΦ z hz).1.1.continuousOn.continuousAt (hopen z h_step_hyp_21172)
    have h2 : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hopen z h_step_hyp_21172)
    exact h1.eventually_lt (h2.add continuousAt_const) (h_step_hyp_38238 z hz)
  obtain ⟨χ, hχ, h_step_hyp_4086⟩ := tensor_liouville_exists_lem_98 hSup hMin C δ hn t Φ (fun i hi => hΦ i (cardSumDef_10 i hi)) ε hε
  have h_le_hyp_3142 : ∀ z ∈ C.matrix_linear_nonempty_lem_12, r₁ ≤ normDef_10 y z → normDef_10 y z ≤ r₂ → χ z < ψ z + 2 * ε := by
    intro z hz h1 h2
    have core_arithmetic_le_lem_1142 : 0 < matrixNormSumDef z := tensor_liouville_lt_lem_26 hz.1
    have hs : 0 < Real.sqrt (matrixNormSumDef z) := Real.sqrt_pos.2 core_arithmetic_le_lem_1142
    obtain ⟨c, h_step_hyp_53444⟩ : ∃ c : ℂ, c = (((Real.sqrt (matrixNormSumDef z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [h_step_hyp_53444]; exact_mod_cast (inv_pos.2 hs).ne'
    have hcz : c • z ∈ K := by
      rw [h_step_hyp_26958]
      refine ⟨⟨nat_deg_eq_of_mvpoly_poly_lem_12 z hz c hc, ?_⟩, ?_⟩
      · rw [norm_le_lem_182, h_step_hyp_53444, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_pow,
          Real.sq_sqrt core_arithmetic_le_lem_1142.le, inv_mul_cancel₀ core_arithmetic_le_lem_1142.ne']
      · show normDef_10 y (c • z) ∈ Icc r₁ r₂
        rw [norm_ne_zero_lem_36 y z hc]
        exact ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (h_step_hyp_13734 hcz)
    have h3 := h_step_hyp_4086 i hi (c • z) (nat_deg_eq_of_mvpoly_poly_lem_12 z hz c hc)
    have h4 : Φ i (c • z) < ψ (c • z) + ε := hwi
    rw [hχ.1.2 c z hc] at h3
    rw [hψ.2 c z hc] at h4
    linarith
  obtain ⟨h_norm_le_hyp_52, h_step_hyp_5100⟩ := (formHeight N n C δ ψ hψ).2.1
  obtain ⟨h_step_hyp_30980, h_step_hyp_12264⟩ := (formHeight N n C δ χ hχ.1).2.1
  set M := |h_norm_le_hyp_52| + |h_step_hyp_30980| + 4 * ε + ε + 1 with hM
  have prop_fld_1538 : 0 ≤ M := by positivity
  obtain ⟨monoSumDef_2, h_step_hyp_50112⟩ : ∃ f : Space2 N → ℝ, f = fun z => Real.smoothTransition ((normDef_10 y z - r₁) / (r₂ - r₁)) :=
    ⟨_, rfl⟩
  have h_step_hyp_7550 : ContDiffOn ℝ ∞ monoSumDef_2 {0}ᶜ := h_step_hyp_50112 ▸
    Real.smoothTransition.contDiff.comp_contDiffOn (((tensor_liouville_eq_zero_lem_82 y).sub contDiffOn_const).div_const _)
  have h_le_hyp_2160 : ∀ z, 0 ≤ monoSumDef_2 z := fun z => by rw [h_step_hyp_50112]; exact Real.smoothTransition.nonneg _
  have hr : 0 < r₂ - r₁ := by rw [hr₁]; linarith
  obtain ⟨ψ', h_step_hyp_53494⟩ : ∃ f : Space2 N → ℝ, f = fun z => ψ z + σ * normDef_10 y z + M * monoSumDef_2 z - 4 * ε := ⟨_, rfl⟩
  have h_step_hyp_13498 : IsMatrixLinearNeZeroPred2 ψ' := by
    refine ⟨h_step_hyp_53494 ▸ ((hψ.1.add (contDiffOn_const.mul (tensor_liouville_eq_zero_lem_82 y))).add
      (contDiffOn_const.mul h_step_hyp_7550)).sub contDiffOn_const, fun c z hc => ?_⟩
    rw [h_step_hyp_53494, h_step_hyp_50112]
    simp only [hψ.2 c z hc, norm_ne_zero_lem_36 y z hc]
  have h_diff_on_diff_eventually_hyp : ∀ z ∈ C.matrix_linear_nonempty_lem_12, ψ' z ≤ χ z + ε → C.IsExpSumExistsPred δ ψ' z := by
    intro z hz hle
    have hg0 := tensor_liouville_le_lem_34 y z
    rcases lt_or_ge (normDef_10 y z) r₁ with h1 | h1
    · obtain ⟨c, hc, hcz, hdist⟩ := h_step_hyp_47996 z hz (h1.le.trans (by rw [hr₁]; linarith))
      have hw0 : c • z ≠ 0 := hcz.1
      have h_step_hyp_46626 : normDef_10 y (c • z) < r₁ := by rw [norm_ne_zero_lem_36 y z hc]; exact h1
      have h_step_hyp_51396 : ψ (c • z) - h_eq_hyp_66 ≤ ψ' (c • z) := by
        rw [h_step_hyp_53494]
        simp only
        have h2 := mul_nonneg hσ.le (tensor_liouville_le_lem_34 y (c • z))
        have h3 := mul_nonneg prop_fld_1538 (h_le_hyp_2160 (c • z))
        have h4 : 4 * ε ≤ h_eq_hyp_66 := by
          rw [h_step_hyp_16728, hr₁]
          nlinarith
        linarith
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ψ' =ᶠ[𝓝 (c • z)] fun u => (ψ u + σ * normDef_10 y u) + -(4 * ε) := by
        have hcont : ContinuousAt (normDef_10 y) (c • z) :=
          (tensor_liouville_eq_zero_lem_82 y).continuousOn.continuousAt (hopen _ hw0)
        filter_upwards [hcont.eventually_lt continuousAt_const h_step_hyp_46626] with u hu
        have h2 : monoSumDef_2 u = 0 := by
          rw [h_step_hyp_50112]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
        rw [h_step_hyp_53494]
        simp only [h2]
        ring
      have h_step_hyp_6334 : ContDiffAt ℝ 2 ψ (c • z) := (hψ.1.contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hg2 : ContDiffAt ℝ 2 (normDef_10 y) (c • z) :=
        ((tensor_liouville_eq_zero_lem_82 y).contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have h_le_hyp_790 : ∀ V, C.ConvexMeasureConeNs6 (c • z) V →
          derivDef_60 ψ' (c • z) V ≤ derivDef_60 ψ (c • z) V + h_eq_hyp_66 * matrixNormDef (c • z) V := by
        intro V _
        rw [complex_analytic_eq_lem_344 matrix_linear_eq_of_mvpoly_poly_lem_12, tensor_liouville_eq_lem_874,
          matrix_linear_eq_lem_13148 h_step_hyp_6334 (g := fun u => σ * normDef_10 y u) (contDiffAt_const.mul hg2), matrix_linear_eq_lem_3230 hg2]
        have hF := (((h_eq_hyp_4872 N 0).2 (c • z) hw0).2 V).2.1
        have hb := ((hbg (c • z) hcz).2 V).2.1
        have h5 : derivDef_60 (normDef_10 y) (c • z) V ≤ |abs_lt_lem_418| * matrixNormDef (c • z) V :=
          (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self abs_lt_lem_418) hF))
        have core_arithmetic_eq_lem_23628 : σ * derivDef_60 (normDef_10 y) (c • z) V ≤ h_eq_hyp_66 * matrixNormDef (c • z) V :=
          calc _ ≤ σ * (|abs_lt_lem_418| * matrixNormDef (c • z) V) := mul_le_mul_of_nonneg_left h5 hσ.le
            _ = (σ * |abs_lt_lem_418|) * matrixNormDef (c • z) V := by ring
            _ ≤ h_eq_hyp_66 * matrixNormDef (c • z) V := mul_le_mul_of_nonneg_right h_abs_le_hyp_254 hF
        linarith
      have hw := hloc (hdist.trans_le (min_le_left _ _)) hcz ψ' h_step_hyp_51396 h_le_hyp_790
      have h2 := ((hSup N n C δ hn).2.2.1 ψ' h_step_hyp_13498 (c • z) hcz).1 c⁻¹ (inv_ne_zero hc) hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    · exfalso
      rw [h_step_hyp_53494] at hle
      simp only at hle
      rcases le_or_gt (normDef_10 y z) r₂ with h2 | h2
      · have h3 := h_le_hyp_3142 z hz h1 h2
        have h4 : σ * r₁ ≤ σ * normDef_10 y z := mul_le_mul_of_nonneg_left h1 hσ.le
        have h5 := mul_nonneg prop_fld_1538 (h_le_hyp_2160 z)
        linarith
      · have h3 : monoSumDef_2 z = 1 := by
          rw [h_step_hyp_50112]
          exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
        rw [h3] at hle
        have h4 := (h_step_hyp_5100 z hz).1
        have h5 := (h_step_hyp_12264 z hz).1
        have core_arithmetic_eq_lem_23628 := mul_nonneg hσ.le hg0
        have h7 := neg_abs_le (ψ z)
        have h_dvd_hyp_98 := le_abs_self (χ z)
        have h_eq_hyp_32 := le_abs_self h_norm_le_hyp_52
        have h_step_hyp_48100 := le_abs_self h_step_hyp_30980
        have h_step_hyp_13094 := abs_le.1 h4
        have h12 := abs_le.1 h5
        linarith [h_step_hyp_13094.1, h12.2]
  obtain ⟨χ', hχ', h_step_hyp_27310⟩ := hMin N n C δ χ ψ' ε hn hε hχ h_step_hyp_13498 h_diff_on_diff_eventually_hyp
  refine ⟨χ', hχ', ?_⟩
  have h1 := (h_step_hyp_27310 y hyp).2
  have hgy : normDef_10 y y = 0 := tensor_liouville_ne_zero_lem_36 hy0
  have hsy : monoSumDef_2 y = 0 := by
    rw [h_step_hyp_50112]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [h_step_hyp_53494] at h1
  simp only [hgy, hsy] at h1
  linarith

end Arithmetic2.Hyperbolic.Log2
