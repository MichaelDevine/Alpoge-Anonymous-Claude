import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs888NormNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P.CoreArithmeticNs888

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem core_arithmetic_eq_lem_21490 (x : ℂ) (k : ℤ) : complexAnalyticDef_42 (x - k) = complexAnalyticDef_42 x := by
  unfold complexAnalyticDef_42
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem core_arithmetic_eq_lem_8826 (k : ℤ) {w : ℂ} (hw : w ∈ MatrixLinearNs4) : artin_galois_eq_zero_of_mvpoly_poly_lem_20 (ModularGroup.T ^ k) w = w + k := by
  have h := core_arithmetic_mem_lem_692 (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem core_arithmetic_eq_lem_12276 (M : ℕ+) (core_arithmetic_le_lem_1694 : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - core_arithmetic_le_lem_1694 : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * core_arithmetic_le_lem_1694) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem core_arithmetic_eq_lem_17410 : WittSubspaceNs386 1 (ComplexAnalyticNs142.coreArithmeticDef_1240 convexMeasureDef_844 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.2.2.2.1) := by
  intro p hp matrix_linear_eq_of_mvpoly_poly_lem_12
  have hJ1 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860
  obtain ⟨IsPolynomialRingsExistsPred146, C, h_mem_hyp_2608⟩ := hJ1.2.2.2.2.2
  have hfB := ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 convexMeasureDef_844 hJ1.2.2.2.1
  have hf1 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) =ᶠ[𝓝 0] 1 := core_arithmetic_eq_lem_22014 _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (matrix_linear_eq_of_mvpoly_poly_lem_12.and (hfB.and hf1))
  obtain ⟨h_step_hyp_28212, h_step_hyp_6628, h_le_hyp_13054⟩ := exp_norm_le_lem_108 hε
  set Y' := max (max h_step_hyp_28212 IsPolynomialRingsExistsPred146) 0 with hY'
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ z : ℂ, Y' < z.im → p.eval (artinGaloisDef_834 z) = 0 := by
    intro z hz
    have h1 : h_step_hyp_28212 ≤ z.im := by linarith [le_max_left h_step_hyp_28212 IsPolynomialRingsExistsPred146, le_max_left (max h_step_hyp_28212 IsPolynomialRingsExistsPred146) 0]
    have h2 : IsPolynomialRingsExistsPred146 ≤ z.im := by linarith [le_max_right h_step_hyp_28212 IsPolynomialRingsExistsPred146, le_max_left (max h_step_hyp_28212 IsPolynomialRingsExistsPred146) 0]
    obtain ⟨hn, hB, h_eq_hyp_8490⟩ := hb (show dist (complexAnalyticDef_42 z) 0 < ε by rw [dist_zero_right]; exact h_le_hyp_13054 z h1)
    have hB' : polynomial_rings_eq_lem_74 (ComplexAnalyticNs142.coreArithmeticDef_1240 convexMeasureDef_844 hJ1.2.2.2.1) (complexAnalyticDef_42 z) = convexMeasureDef_844 (complexAnalyticDef_42 z) := hB
    have h_step_hyp_18510 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) (complexAnalyticDef_42 z) = 1 := h_eq_hyp_8490
    have hj := (h_mem_hyp_2608 z h2).1
    have coeff_ne_zero_of_val_lem : convexMeasureDef_844 (complexAnalyticDef_42 z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(polynomial_rings_eq_lem_74 (ComplexAnalyticNs142.coreArithmeticDef_1240 convexMeasureDef_844 hJ1.2.2.2.1) (complexAnalyticDef_42 z) ≠ 0 ∧
        p.eval (polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) (complexAnalyticDef_42 z) / polynomial_rings_eq_lem_74 (ComplexAnalyticNs142.coreArithmeticDef_1240 convexMeasureDef_844 hJ1.2.2.2.1) (complexAnalyticDef_42 z)) ≠ 0) := hn
    rw [hB', h_step_hyp_18510] at hn2
    have zmodDef_48 : 1 / convexMeasureDef_844 (complexAnalyticDef_42 z) = artinGaloisDef_834 z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [zmodDef_48] at hn2
    by_contra hc
    exact hn2 ⟨coeff_ne_zero_of_val_lem, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h_mem_hyp_4184 : {z : ℂ | Y' < z.im} ⊆ MatrixLinearNs4 := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine complex_analytic_prop_lem_30 hJ1 hUo h_mem_hyp_4184 hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact witt_subspace_prop_of_mvpoly_poly_lem_138 z hz

theorem core_arithmetic_eq_lem_4944 (h_step_hyp_8718 : IsCombinatoricsGraphExistsPred36) : WittSubspaceStruct214 := by
  classical
  intro n V i hi
  have hJ1 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860
  obtain ⟨IsPolynomialRingsExistsPred146, C, h_mem_hyp_2608⟩ := hJ1.2.2.2.2.2
  set h_poly_hyp_20 := ComplexAnalyticNs142.coreArithmeticDef_1240 convexMeasureDef_844 hJ1.2.2.2.1 with h_step_hyp_10844
  obtain ⟨M, h_step_hyp_14964, -, h_norm_lt_hyp_26⟩ := matrix_linear_prop_of_matrix_lem h_step_hyp_8718 V i hi 1 h_poly_hyp_20 core_arithmetic_eq_lem_17410
  have prop_fld_1538 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 convexMeasureDef_844 hJ1.2.2.2.1
  have hf1 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) =ᶠ[𝓝 0] 1 := core_arithmetic_eq_lem_22014 _ _ rfl
  obtain ⟨h_eq_hyp_8616, prop_fld_734, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨h_step_hyp_28212, -, h_le_hyp_13054⟩ := exp_norm_le_lem_108 prop_fld_734
  set core_arithmetic_le_lem_1694 := max h_step_hyp_14964 1 with h_step_hyp_24794
  have h_le_hyp_6062 : 1 ≤ core_arithmetic_le_lem_1694 := le_max_right _ _
  set h_inj_hyp_290 : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * core_arithmetic_le_lem_1694) with h_step_hyp_36598
  have h_step_hyp_43740 : ∀ q, (h_inj_hyp_290 q).im = M * core_arithmetic_le_lem_1694 := fun q => by simp [h_step_hyp_36598]
  obtain ⟨complexAnalyticDef_78, h_step_hyp_55164, h_step_hyp_51232⟩ := h_norm_lt_hyp_26 core_arithmetic_le_lem_1694 (le_max_left _ _) M h_inj_hyp_290 (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * core_arithmetic_le_lem_1694)‖, fun _ _ => le_rfl⟩
    ⟨M * core_arithmetic_le_lem_1694, by positivity, fun q _ => (h_step_hyp_43740 q).ge⟩
  obtain ⟨IsMatrixLinearExistsPred544, h_tendsto_hyp_104⟩ := complex_analytic_le_of_mvpoly_poly_lem_4 hJ1 complexAnalyticDef_78 V.G
  set wittSubspaceDef_116 := max IsMatrixLinearExistsPred544 1 with h_step_hyp_26502
  have h_le_hyp_7980 : 1 ≤ wittSubspaceDef_116 := le_max_right _ _
  set Y := max (M * (wittSubspaceDef_116 + core_arithmetic_le_lem_1694)) (max h_step_hyp_28212 IsPolynomialRingsExistsPred146) with h_step_hyp_54166
  have h_step_hyp_13420 : ∀ β ∈ complexAnalyticDef_78, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * core_arithmetic_le_lem_1694) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_step_hyp_55164 β hβ
    simp [ArtinGaloisNs1844.β, he, hφ, h_step_hyp_36598]
  have h_mem_hyp_1416 : ∀ β ∈ complexAnalyticDef_78, ∀ w : ℂ, M * core_arithmetic_le_lem_1694 < w.im → ∃ u ∈ MatrixLinearNs4, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - core_arithmetic_le_lem_1694 : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - core_arithmetic_le_lem_1694 : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [h_step_hyp_13420 β hβ]
      exact core_arithmetic_eq_lem_12276 M core_arithmetic_le_lem_1694 w _ (by field_simp)
  have val_fld_1804 : ∀ β ∈ complexAnalyticDef_78, ∀ u : ℂ, wittSubspaceDef_116 ≤ u.im → artinGaloisDef_534 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine artin_galois_eq_lem_1870 V β i (fun k hk => ?_) ?_ (h_tendsto_hyp_104 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_step_hyp_55164 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [ArtinGaloisNs1844.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * core_arithmetic_le_lem_1694 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have h_mem_hyp_4184 : {w : ℂ | M * core_arithmetic_le_lem_1694 < w.im} ⊆ MatrixLinearNs4 := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * core_arithmetic_le_lem_1694 := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * core_arithmetic_le_lem_1694 < w.im}).Nonempty :=
        ⟨Complex.I * ((M * core_arithmetic_le_lem_1694 + 1 : ℝ) : ℂ), by simp⟩
      refine (complex_analytic_prop_lem_30 hJ1 hUo h_mem_hyp_4184 hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, h_mem_hyp_2256⟩ := h_mem_hyp_1416 β hβ w hw
      exact ⟨u, hu, h_mem_hyp_2256⟩
  have h_step_hyp_10654 : M * (wittSubspaceDef_116 + core_arithmetic_le_lem_1694) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(complexAnalyticDef_78.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => h_mem_hyp_1416 β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨h_le_hyp_13302, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(h_step_hyp_55164 β h_le_hyp_13302).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have h_le_hyp_13550 : IsPolynomialRingsExistsPred146 ≤ (z i).im := by linarith [le_max_right h_step_hyp_28212 IsPolynomialRingsExistsPred146, le_max_right (M * (wittSubspaceDef_116 + core_arithmetic_le_lem_1694)) (max h_step_hyp_28212 IsPolynomialRingsExistsPred146)]
    have h_le_hyp_11302 : h_step_hyp_28212 ≤ (z i).im := by linarith [le_max_left h_step_hyp_28212 IsPolynomialRingsExistsPred146, le_max_right (M * (wittSubspaceDef_116 + core_arithmetic_le_lem_1694)) (max h_step_hyp_28212 IsPolynomialRingsExistsPred146)]
    set x := (z i).re / M with h_step_hyp_6264
    set IsCoreArithmeticLePred110 : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with h_step_hyp_20292
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - core_arithmetic_le_lem_1694 : ℝ) : ℂ) with h_step_hyp_42056
    have hfr : Int.fract x * M = (z i - IsCoreArithmeticLePred110).re := by
      rw [Complex.sub_re, Complex.intCast_re, h_step_hyp_20292]
      push_cast
      rw [← Int.self_sub_floor, h_step_hyp_6264]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * core_arithmetic_le_lem_1694) = z i - IsCoreArithmeticLePred110 := by
      have h := core_arithmetic_eq_lem_12276 M core_arithmetic_le_lem_1694 (z i - IsCoreArithmeticLePred110) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have h_step_hyp_62282 : u.im = (z i).im / M - core_arithmetic_le_lem_1694 := by simp [h_step_hyp_42056]
    have h_le_hyp_5066 : wittSubspaceDef_116 ≤ u.im := by
      rw [h_step_hyp_62282, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have h_mem_hyp_98 : u ∈ R := ⟨by simp [h_step_hyp_42056, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [h_step_hyp_42056] using h, by linarith⟩
    have hq : complexAnalyticDef_42 (u + Complex.I * core_arithmetic_le_lem_1694) ^ (M : ℕ) = complexAnalyticDef_42 (z i) := by
      rw [← core_arithmetic_eq_lem_21490 (z i) IsCoreArithmeticLePred110, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * core_arithmetic_le_lem_1694) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * core_arithmetic_le_lem_1694) + 0 by
          push_cast
          ring, norm_exists_lem_64]
      simp [complexAnalyticDef_42]
    have ht : dist (complexAnalyticDef_42 (z i)) 0 < h_eq_hyp_8616 := by
      rw [dist_zero_right]
      exact h_le_hyp_13054 _ h_le_hyp_11302
    obtain ⟨hB1, h_step_hyp_13094⟩ := hb1 ht
    have h_eq_hyp_8044 : polynomial_rings_eq_lem_74 h_poly_hyp_20 (complexAnalyticDef_42 (z i)) = convexMeasureDef_844 (complexAnalyticDef_42 (z i)) := hB1
    have h_step_hyp_10164 : polynomial_rings_eq_lem_74 (1 : CoreArithmeticNs16) (complexAnalyticDef_42 (z i)) = 1 := h_step_hyp_13094
    have hj := (h_mem_hyp_2608 (z i) h_le_hyp_13550).1
    have coeff_ne_zero_of_val_lem : convexMeasureDef_844 (complexAnalyticDef_42 (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := h_step_hyp_51232 z hz hV u hu0 (by rw [hq, h_eq_hyp_8044]; exact coeff_ne_zero_of_val_lem)
      (by rw [hq, h_eq_hyp_8044, h_step_hyp_10164, one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ IsCoreArithmeticLePred110 else g k h
    have log_height_finrank_le_lem_48 : z = arithmeticAction γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [arithmeticAction, γ, dif_pos rfl]
        rw [core_arithmetic_eq_lem_8826 IsCoreArithmeticLePred110 (core_arithmetic_mem_lem_1152 β hu0 _), h_step_hyp_13420 β hβ u, hzu]
        ring
      · simp only [arithmeticAction, γ, dif_neg hk]
        exact hg' k hk
    have h_step_hyp_59466 : artinGaloisDef_534 (β.β u) ∈ V.V := by
      rw [← core_arithmetic_eq_lem_19118 hJ1 γ (fun k => core_arithmetic_mem_lem_1152 β hu0 k), ← log_height_finrank_le_lem_48]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, val_fld_1804 β hβ u h_le_hyp_5066 h_step_hyp_59466⟩, u, h_mem_hyp_98, γ, ?_, log_height_finrank_le_lem_48⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * wittSubspaceDef_116 := by positivity
    nlinarith

end

end PolynomialRingsNs360.P.CoreArithmeticNs888

namespace PolynomialRingsNs360.P

theorem core_arithmetic_eq_lem_24716 (val_fld_5744 : CoreArithmeticNs2978) : CoreArithmeticNs1156 :=
  ⟨CoreArithmeticNs888.core_arithmetic_eq_lem_23718 val_fld_5744.2.2, CoreArithmeticNs888.core_arithmetic_eq_lem_4944 val_fld_5744.2.2⟩

end PolynomialRingsNs360.P
