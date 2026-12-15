import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1790

open MeasureTheory Set Filter Topology
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8)

theorem sqrt_norm_sum_le_lem {P M D : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * D) : P ^ 2 ≤ M * D := by
  rcases hP.eq_or_lt with rfl | hP
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hM.eq_or_lt with rfl | hM
  · exfalso
    have h1 := h ((D + 1) / P) (by positivity)
    rw [mul_zero, zero_add, inv_div] at h1
    have h2 : P / (D + 1) * D < P := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (P / M) (by positivity)
    rw [inv_div, div_mul_cancel₀ _ hM.ne'] at h1
    have h2 : P ≤ M / P * D := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hP] at h2
    nlinarith

theorem convex_measure_le_lem_1482 {X R c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X ≤ R + ε * c) : X ≤ R := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hc' : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : 0 < (X - R) / (2 * max c 1) := div_pos (by linarith) (by positivity)
  have hε : 0 < min 1 ((X - R) / (2 * max c 1)) := lt_min one_pos hq
  have h1 := h _ hε (min_le_left _ _)
  have h2 : min 1 ((X - R) / (2 * max c 1)) * c ≤ min 1 ((X - R) / (2 * max c 1)) * max c 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have h3 : min 1 ((X - R) / (2 * max c 1)) * max c 1 ≤ (X - R) / 2 := by
    calc min 1 ((X - R) / (2 * max c 1)) * max c 1
        ≤ (X - R) / (2 * max c 1) * max c 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hc'.le
      _ = (X - R) / 2 := by field_simp
  linarith

theorem convex_measure_eq_lem_6278 {n : ℕ} {f g : Space2 n → ℝ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    diffDerivDef f y v = diffDerivDef g y v := by
  have h' : (fun z => (f z : ℂ)) =ᶠ[𝓝 y] fun z => (g z : ℂ) := h.mono fun z hz => by simp [hz]
  simp only [diffDerivDef, Hyperbolic.derivDef_8, h'.fderiv_eq]

theorem cont_eq_lem_56 {n : ℕ} : Continuous (fun v : Space2 n => matrixNormSumDef v) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem polynomial_rings_le_lem_1180 {n : ℕ} (v : Space2 n) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem convex_measure_ne_zero_lem_68 {n : ℕ} : matrixNormSumDef (0 : Space2 n) = 0 := by
  simp [Hyperbolic.matrixNormSumDef]

section
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} (C : CoreArithmeticNs1474 Y n)
  {W : Set (Space2 n)}

theorem convex_measure_prop_lem_792 (hW : W ⊆ C.base) {O : Set (Space2 n)} {σ : Space2 n → Y}
    (h : (C.core_arithmetic_prop_of_inj_lem W).IsDiffOnDiffMemPred O σ) : C.IsDiffOnDiffMemPred O σ :=
  ⟨h.1, h.2.1.trans hW, h.2.2.1, h.2.2.2⟩

theorem convex_measure_prop_lem_1718 (hW : W ⊆ C.base) {v : Y → Space2 n} (h : C.Closed2 v) :
    (C.core_arithmetic_prop_of_inj_lem W).Closed2 v :=
  fun O σ hs => h O σ (convex_measure_prop_lem_792 C hW hs)

theorem convex_measure_prop_lem_112 (hW : W ⊆ C.base) {a : Y → Space2 n} {b : Y → ℂ} (h : C.IsConvexMeasureEqPred162 a b) :
    (C.core_arithmetic_prop_of_inj_lem W).IsConvexMeasureEqPred162 a b :=
  fun O σ hs => h O σ (convex_measure_prop_lem_792 C hW hs)

omit [TopologicalSpace Y] in
theorem convex_measure_prop_lem_1596 (hW : W ⊆ C.base) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} (h : C.Smooth2 f) : (C.core_arithmetic_prop_of_inj_lem W).Smooth2 f :=
  fun x hx => h x (hW hx)

end

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred2702 := by
  intro matrix_linear_eq_lem_7804 h_step_hyp_5954 h_step_hyp_40528 h_eq_hyp_5880 h_le_hyp_15198 n Y _ _ C φ F τ A v hC hB hφ hτ hA h_step_hyp_21340 core_arithmetic_eq_lem_15176 hFi hH a K ha hK
  have MatrixLinearNs556 := matrix_linear_eq_lem_7804.germ n Y C hC
  have ArtinGaloisNs2070 := matrix_linear_eq_lem_7804.mass n Y C hC
  have ArtinGaloisNs1316 := matrix_linear_eq_lem_7804.form n Y C hC
  have h_eq_hyp_4878 := matrix_linear_eq_lem_7804.second
  obtain ⟨hKc, h_step_hyp_46810, ha0⟩ := hK
  obtain ⟨PolynomialRingsNs1066, W, τ', h_ne_zero_hyp_72, h_eq_hyp_8942, hKG, h_eq_hyp_3202, h_cont_hyp_88, h_step_hyp_11080, h_step_hyp_42574, h_step_hyp_46762, hκ⟩ :=
    h_step_hyp_5954 n C.base K τ hB hKc h_step_hyp_46810 hτ (fun y hy => (h_step_hyp_21340 y hy).1)
  have hW : W ⊆ C.base := subset_closure.trans h_step_hyp_11080
  have hC' : (C.core_arithmetic_prop_of_inj_lem W).CoreArithmeticNs3170 := MatrixLinearNs556.restrict W h_eq_hyp_8942 hW
  have h_eq_hyp_2606 := matrix_linear_eq_lem_7804.mass n Y (C.core_arithmetic_prop_of_inj_lem W) hC'
  have hμ' : (C.core_arithmetic_prop_of_inj_lem W).μ = C.μ.restrict (C.p ⁻¹' W) := rfl
  have hL : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.matrix_linear_prop_of_mvpoly_poly_lem_2 →
      ∀ q, MemLp g q (C.core_arithmetic_prop_of_inj_lem W).μ :=
    fun E _ g hg => ((ArtinGaloisNs2070.cont E g hg).2.2 W h_eq_hyp_8942 h_cont_hyp_88 h_step_hyp_11080).2
  have h_surj_hyp_32 : C.Smooth2 φ := hφ.1
  have hφc : ContinuousOn φ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (MatrixLinearNs556.smooth ℝ φ h_surj_hyp_32).1
  have hvs : C.Smooth2 v := (ArtinGaloisNs1316.exact v core_arithmetic_eq_lem_15176).1
  have h_step_hyp_25646 : C.Closed2 v := (ArtinGaloisNs1316.exact v core_arithmetic_eq_lem_15176).2
  have hvc : ContinuousOn v C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (MatrixLinearNs556.smooth (Space2 n) v hvs).1
  have hac : ContinuousOn a C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (MatrixLinearNs556.smooth (Space2 n) a ha).1
  obtain ⟨hbs, supp_coeff_le_of_mvpoly_poly_lem_80, h_step_hyp_50392⟩ := ArtinGaloisNs1316.val_iff_lem_160 a ha
  have polynomial_rings_eq_lem_496 : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, C.p x ∉ K → C.val_iff_lem_160 a x = 0 := (h_step_hyp_50392 K ⟨hKc, h_step_hyp_46810, ha0⟩).2.2
  have hbc : ContinuousOn (C.val_iff_lem_160 a) C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (MatrixLinearNs556.smooth ℂ (C.val_iff_lem_160 a) hbs).1
  have hpc : ∀ (g : Space2 n → ℝ), ContinuousOn g C.base → ContinuousOn (fun x => g (C.p x)) C.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    fun g hg => hg.comp hC.cont.continuousOn (fun x hx => hx)
  have h_eq_hyp_2388 := hpc τ hτ.continuousOn
  have h_step_hyp_34548 := hpc A hA
  set P := ‖∫ x, mvpoly_poly_eq_lem_28 (v x) (a x) ∂C.μ‖ with hP
  set M := ∫ x, F x * Real.exp (-φ x) ∂C.μ with hM
  set CoreArithmeticNs646 := ∫ x, ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ with hD0
  set CoreArithmeticNs740 := ∫ x, matrixNormSumDef (a x) * Real.exp (φ x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ with h_lt_hyp_1186
  set V := ∫ x, matrixNormSumDef (v x) * Real.exp (-φ x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ with hV
  have prop_fld_1538 : 0 ≤ M := integral_nonneg_of_ae <| ArtinGaloisNs2070.prop_fld_1678.mono fun x hx =>
    mul_nonneg (hH x hx).1 (Real.exp_pos _).le
  have h_lt_hyp_876 : 0 ≤ CoreArithmeticNs646 := integral_nonneg_of_ae <| ArtinGaloisNs2070.prop_fld_1678.mono fun x hx => by
    have := h_step_hyp_21340 (C.p x) hx
    dsimp only [Pi.zero_apply]
    have : 0 < τ (C.p x) + A (C.p x) := by linarith
    positivity
  have h_step_hyp_48220 : ∫ x, mvpoly_poly_eq_lem_28 (v x) (a x) ∂C.μ = ∫ x, mvpoly_poly_eq_lem_28 (v x) (a x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ := by
    rw [hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ArtinGaloisNs2070.prop_fld_1678] with x hx hxW
    have : a x = 0 := ha0 x hx fun hxK => hxW (h_eq_hyp_3202 (hKG hxK))
    simp [this, mvpoly_poly_eq_lem_28]
  have h_step_hyp_2874 : CoreArithmeticNs646 = ∫ x, ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))
      ∂(C.core_arithmetic_prop_of_inj_lem W).μ := by
    rw [hD0, hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ArtinGaloisNs2070.prop_fld_1678] with x hx hxW
    have : C.val_iff_lem_160 a x = 0 := polynomial_rings_eq_lem_496 x hx fun hxK => hxW (h_eq_hyp_3202 (hKG hxK))
    simp [this]
  have h_step_hyp_14360 : ∫ x, F x * Real.exp (-φ x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ ≤ M := by
    rw [hμ']
    exact setIntegral_le_integral hFi (ArtinGaloisNs2070.prop_fld_1678.mono fun x hx =>
      mul_nonneg (hH x hx).1 (Real.exp_pos _).le)
  have h_witt_ne_hyp : Integrable (fun x => matrixNormSumDef (v x) * Real.exp (-φ x)) (C.core_arithmetic_prop_of_inj_lem W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((cont_eq_lem_56.comp_continuousOn hvc).mul
      (Real.continuous_exp.comp_continuousOn hφc.neg)) 1)
  have h_integrable_hyp_64 : Integrable (fun x => ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)))
      (C.core_arithmetic_prop_of_inj_lem W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((hbc.norm.pow 2).mul ((h_eq_hyp_2388.add h_step_hyp_34548).mul
      (Real.continuous_exp.comp_continuousOn hφc))) 1)
  have h_le_hyp_1532 : Integrable (fun x => F x * Real.exp (-φ x)) (C.core_arithmetic_prop_of_inj_lem W).μ := by
    rw [hμ']; exact hFi.restrict
  have key : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      2 * P ≤ t * M + t⁻¹ * CoreArithmeticNs646 + ε * ((t⁻¹ + 1) * CoreArithmeticNs740 + V) := by
    intro t ht ε hε prop_fld_734
    obtain ⟨κ, hκs, h_mem_hyp_1908, h_step_hyp_27266, h_step_hyp_22972⟩ := hκ (ε ^ 2) (by positivity)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Y → ℝ, ψ = fun x => φ x + κ (C.p x) := ⟨_, rfl⟩
    have h_step_hyp_46412 : ∀ x, ψ x = φ x + κ (C.p x) := fun x => by rw [hψ]
    obtain ⟨hψs, h_step_hyp_15300⟩ := ArtinGaloisNs1316.core_arithmetic_eq_of_matrix_lem_476 φ κ h_surj_hyp_32 hκs
    rw [← hψ] at hψs h_step_hyp_15300
    have h_step_hyp_23174 : ContinuousOn ψ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := (MatrixLinearNs556.smooth ℝ ψ hψs).1
    obtain ⟨c, hc⟩ := ((ArtinGaloisNs2070.cont ℝ ψ h_step_hyp_23174).2.2 W h_eq_hyp_8942 h_cont_hyp_88 h_step_hyp_11080).1
    have h_measurable_hyp_84 : AEStronglyMeasurable ψ (C.core_arithmetic_prop_of_inj_lem W).μ := by
      rw [hμ']; exact (ArtinGaloisNs2070.cont ℝ ψ h_step_hyp_23174).1.restrict
    have h_step_hyp_25816 : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, C.p x ∈ K → ψ x = φ x := fun x _ hxK => by
      rw [h_step_hyp_46412, h_mem_hyp_1908 _ hxK, add_zero]
    obtain ⟨α, h_step_hyp_9590, h_step_hyp_32828, h_step_hyp_34138, h_le_hyp_7408, h_step_hyp_4492⟩ := h_step_hyp_40528 n Y (C.core_arithmetic_prop_of_inj_lem W) ψ c a v (C.val_iff_lem_160 a) hC'
      (h_step_hyp_23174.mono fun x hx => hW hx) (fun x hx => by simpa [Real.norm_eq_abs] using hc x hx)
      (hL _ a hac 2) (convex_measure_prop_lem_112 C hW supp_coeff_le_of_mvpoly_poly_lem_80) (hL _ v hvc 2) (convex_measure_prop_lem_1718 C hW h_step_hyp_25646)
    obtain ⟨h_le_hyp_12454, h_prod_le_hyp_10⟩ := h_eq_hyp_5880 n Y (C.core_arithmetic_prop_of_inj_lem W) ψ τ' α (C.val_iff_lem_160 a) hC' (convex_measure_prop_lem_1596 C hW hψs)
      h_step_hyp_42574 h_step_hyp_9590 (hL _ _ hbc 2) h_step_hyp_32828 h_step_hyp_34138
    have h_integrable_hyp_80 : Integrable (fun x => defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.val_iff_lem_160 a x))
        (C.core_arithmetic_prop_of_inj_lem W).μ := h_le_hyp_12454
    have h_integral_hyp_48 : ∫ x, defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.val_iff_lem_160 a x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ ≤ 0 :=
      h_prod_le_hyp_10
    have h_step_hyp_14612 : Integrable (fun x => matrixNormSumDef (α x) * Real.exp (-ψ x)) (C.core_arithmetic_prop_of_inj_lem W).μ := by
      have h1 : Integrable (fun x => matrixNormSumDef (α x)) (C.core_arithmetic_prop_of_inj_lem W).μ := by
        have h_eq_hyp_6706 := h_step_hyp_9590.aestronglyMeasurable
        refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm h_eq_hyp_6706).mp h_step_hyp_9590).const_mul n)
          (cont_eq_lem_56.comp_aestronglyMeasurable h_eq_hyp_6706) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (polynomial_rings_le_lem_1180 _)]
        exact (matrix_linear_eq_lem_7804.first.bound n (fun _ => 0) 0 (α x) 0).2.2.2
      refine h1.mul_bdd (c := Real.exp c)
        (Real.continuous_exp.comp_aestronglyMeasurable h_measurable_hyp_84.neg) ?_
      filter_upwards [h_eq_hyp_2606.prop_fld_1678] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := hc x hx
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (ψ x)]
    have h_integral_le_hyp_8 : 0 ≤ ∫ x, matrixNormSumDef (α x) * Real.exp (-ψ x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ :=
      integral_nonneg fun x => mul_nonneg (polynomial_rings_le_lem_1180 _) (Real.exp_pos _).le
    have h_mem_hyp_4276 : ∫ x, matrixNormSumDef (a x) * Real.exp (ψ x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ = CoreArithmeticNs740 := by
      rw [h_lt_hyp_1186]
      refine integral_congr_ae ?_
      filter_upwards [h_eq_hyp_2606.prop_fld_1678] with x hx
      by_cases hxK : C.p x ∈ K
      · rw [h_step_hyp_25816 x (hW hx) hxK]
      · simp [ha0 x (hW hx) hxK, convex_measure_ne_zero_lem_68]
    have matrix_linear_exists_lem_288 : ∀ x ∈ (C.core_arithmetic_prop_of_inj_lem W).matrix_linear_prop_of_mvpoly_poly_lem_2, 2 * ‖mvpoly_poly_eq_lem_28 (v x) (Real.exp (-ψ x) • α x)‖ ≤
        t * (F x * Real.exp (-φ x)) + t⁻¹ * (defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.val_iff_lem_160 a x) +
          ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (matrixNormSumDef (α x) * Real.exp (-ψ x)) + ε * (matrixNormSumDef (v x) * Real.exp (-φ x)) := by
      intro x hxW
      have hx : x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := hW hxW
      have hy : (ψ ∘ C.sec x) (C.p x) = ψ x := by rw [Function.comp_apply, MatrixLinearNs556.prop_fld_1800 x hx]
      obtain ⟨hF0, hQ⟩ := hH x hx
      have h_le_hyp_11832 : 0 ≤ τ' (C.p x) := h_step_hyp_42574.2.2.2 _
      have h_step_hyp_32662 : C.core_arithmetic_eq_of_matrix_lem_476 ψ x (α x) = C.core_arithmetic_eq_of_matrix_lem_476 φ x (α x) + derivDef_60 κ (C.p x) (α x) := h_step_hyp_15300 x hx (α x)
      obtain ⟨h_le_hyp_5262, h_le_hyp_1028⟩ := h_step_hyp_27266 (C.p x) hx
      have val_fld_2826 : 0 ≤ (t⁻¹ * ε ^ 2 + ε) * (matrixNormSumDef (α x) * Real.exp (-ψ x)) := by
        have := polynomial_rings_le_lem_1180 (α x); positivity
      have val_fld_1674 : 0 ≤ ε * (matrixNormSumDef (v x) * Real.exp (-φ x)) := by
        have := polynomial_rings_le_lem_1180 (v x); positivity
      have val_fld_2138 : 0 ≤ t * (F x * Real.exp (-φ x)) := by positivity
      by_cases h_step_hyp_56972 : C.p x ∈ PolynomialRingsNs1066
      · have matrix_linear_eq_of_mvpoly_poly_lem_12 : τ' =ᶠ[𝓝 (C.p x)] τ := eventuallyEq_of_mem (h_ne_zero_hyp_72.mem_nhds h_step_hyp_56972) h_step_hyp_46762
        have h_step_hyp_46440 : τ' (C.p x) = τ (C.p x) := h_step_hyp_46762 h_step_hyp_56972
        have hlv : derivDef_60 τ' (C.p x) (α x) = derivDef_60 τ (C.p x) (α x) :=
          (h_eq_hyp_4878.prop_fld_138 n τ' τ (C.p x) (α x)).2 matrix_linear_eq_of_mvpoly_poly_lem_12
        have hrd : diffDerivDef τ' (C.p x) (α x) = diffDerivDef τ (C.p x) (α x) := convex_measure_eq_lem_6278 matrix_linear_eq_of_mvpoly_poly_lem_12 _
        have h1 := (h_le_hyp_15198 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.val_iff_lem_160 a x) (F x) (A (C.p x))
          (C.core_arithmetic_eq_of_matrix_lem_476 φ x (α x)) (φ x) t ε ht hε hF0 h_le_hyp_11832
          (show C.core_arithmetic_eq_of_matrix_lem_476 φ x (α x) ≤ C.core_arithmetic_eq_of_matrix_lem_476 ψ x (α x) by rw [h_step_hyp_32662]; linarith [h_le_hyp_1028 (α x)])
          (by rw [hy, h_step_hyp_46412]; linarith)).1 (h_step_hyp_21340 _ hx).2
          (by rw [h_step_hyp_46440, hlv, hrd]; exact (hQ (α x)).1) (by rw [h_step_hyp_46440, hlv, hrd]; exact (hQ (α x)).2)
        rw [hy, h_step_hyp_46440] at h1
        have hbe : ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (ψ x)) =
            ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) := by
          by_cases hxK : C.p x ∈ K
          · rw [h_step_hyp_25816 x hx hxK]
          · simp [polynomial_rings_eq_lem_496 x hx hxK]
        rw [hbe] at h1
        linarith
      · have h_mem_hyp_1796 : C.p x ∈ W \ PolynomialRingsNs1066 := ⟨hxW, h_step_hyp_56972⟩
        have hbx : C.val_iff_lem_160 a x = 0 := polynomial_rings_eq_lem_496 x hx fun hxK => h_step_hyp_56972 (hKG hxK)
        obtain ⟨h_step_hyp_22132, h_sqrt_le_hyp_18⟩ := h_step_hyp_22972 _ h_mem_hyp_1796
        have h2 := (h_le_hyp_15198 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.val_iff_lem_160 a x) (F x) (A (C.p x))
          (derivDef_60 κ (C.p x) (α x)) (φ x) t ε ht hε hF0 h_le_hyp_11832
          (show derivDef_60 κ (C.p x) (α x) ≤ C.core_arithmetic_eq_of_matrix_lem_476 ψ x (α x) by
            rw [h_step_hyp_32662]; linarith [hφ.2 x hx (α x)])
          (by rw [hy, h_step_hyp_46412]; linarith)).2 (h_sqrt_le_hyp_18 (α x)) (by
            rw [hy, h_step_hyp_46412, neg_add, Real.exp_add]
            have := mul_le_mul_of_nonneg_left h_step_hyp_22132 (Real.exp_pos (-φ x)).le
            linarith)
        rw [hy] at h2
        rw [hbx]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero]
        linarith
    have hmi : Integrable (fun x => t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.val_iff_lem_160 a x) +
          ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (matrixNormSumDef (α x) * Real.exp (-ψ x)) + ε * (matrixNormSumDef (v x) * Real.exp (-φ x)))
        (C.core_arithmetic_prop_of_inj_lem W).μ :=
      (((h_le_hyp_1532.const_mul t).add ((h_integrable_hyp_80.add h_integrable_hyp_64).const_mul t⁻¹)).add (h_step_hyp_14612.const_mul _)).add
        (h_witt_ne_hyp.const_mul ε)
    have hmono : 2 * P ≤ ∫ x, (t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (defect τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.val_iff_lem_160 a x) +
          ‖C.val_iff_lem_160 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (matrixNormSumDef (α x) * Real.exp (-ψ x)) + ε * (matrixNormSumDef (v x) * Real.exp (-φ x)))
        ∂(C.core_arithmetic_prop_of_inj_lem W).μ := by
      rw [hP, h_step_hyp_48220, h_step_hyp_4492]
      calc 2 * ‖∫ x, mvpoly_poly_eq_lem_28 (v x) (Real.exp (-ψ x) • α x) ∂(C.core_arithmetic_prop_of_inj_lem W).μ‖
          ≤ 2 * ∫ x, ‖mvpoly_poly_eq_lem_28 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.core_arithmetic_prop_of_inj_lem W).μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
        _ = ∫ x, 2 * ‖mvpoly_poly_eq_lem_28 (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.core_arithmetic_prop_of_inj_lem W).μ :=
            (integral_const_mul _ _).symm
        _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hmi
            (h_eq_hyp_2606.prop_fld_1678.mono matrix_linear_exists_lem_288)
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add h_integrable_hyp_80 h_integrable_hyp_64, ← h_step_hyp_2874] at hmono
    any_goals first
      | exact ((h_le_hyp_1532.const_mul t).add ((h_integrable_hyp_80.add h_integrable_hyp_64).const_mul t⁻¹)).add (h_step_hyp_14612.const_mul _)
      | exact h_witt_ne_hyp.const_mul ε
      | exact (h_le_hyp_1532.const_mul t).add ((h_integrable_hyp_80.add h_integrable_hyp_64).const_mul t⁻¹)
      | exact h_step_hyp_14612.const_mul _
      | exact h_le_hyp_1532.const_mul t
      | exact (h_integrable_hyp_80.add h_integrable_hyp_64).const_mul t⁻¹
    have s1 := mul_le_mul_of_nonneg_left h_step_hyp_14360 ht.le
    have s2 := mul_le_mul_of_nonneg_left h_integral_hyp_48 (inv_nonneg.2 ht.le)
    have hk : t⁻¹ * ε ^ 2 + ε ≤ ε * (t⁻¹ + 1) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [inv_nonneg.2 ht.le]
    have witt_subspace_eq_lem_2272 := mul_le_mul hk (h_le_hyp_7408.trans h_mem_hyp_4276.le) h_integral_le_hyp_8 (by positivity)
    nlinarith
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * CoreArithmeticNs646 := fun t ht =>
    convex_measure_le_lem_1482 (key t ht)
  exact sqrt_norm_sum_le_lem (norm_nonneg _) prop_fld_1538 h_lt_hyp_876 core_arithmetic_eq_of_matrix_lem_356

end ConvexMeasureNs1790

theorem ConvexMeasureNs1790 : IsCoreArithmeticEqPred2702 := by
  exact ConvexMeasureNs1790.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
