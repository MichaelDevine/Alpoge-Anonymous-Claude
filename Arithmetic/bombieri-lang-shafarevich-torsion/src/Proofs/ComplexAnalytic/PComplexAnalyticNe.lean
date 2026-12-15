import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.CoreArithmetic.PCoreArithmetic1240
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P

open Filter Topology

noncomputable section

namespace ComplexAnalyticNs142

theorem complex_analytic_ne_zero_lem_80 (u : ℂ) : complexAnalyticDef_42 u ≠ 0 := Complex.exp_ne_zero _

theorem tensor_liouville_eq_lem_242 (a b : ℂ) : complexAnalyticDef_42 (a + b) = complexAnalyticDef_42 a * complexAnalyticDef_42 b := by
  unfold complexAnalyticDef_42
  rw [mul_add, Complex.exp_add]

theorem complex_analytic_eventually_lem_38 (n : ℕ) (u : ℂ) : complexAnalyticDef_42 ((n : ℂ) * u) = complexAnalyticDef_42 u ^ n := by
  unfold complexAnalyticDef_42
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem complex_analytic_le_lem {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ IsPolynomialRingsExistsPred146 : ℝ, ∀ u : ℂ, IsPolynomialRingsExistsPred146 ≤ u.im → P (complexAnalyticDef_42 u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, exp_norm_eq_lem_42]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem complex_analytic_le_lem_30 {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ IsPolynomialRingsExistsPred146 : ℝ, ∀ u : ℂ, IsPolynomialRingsExistsPred146 ≤ u.im → P (complexAnalyticDef_42 u) := by
  obtain ⟨IsPolynomialRingsExistsPred146, hY⟩ := complex_analytic_le_lem (eventually_nhdsWithin_iff.mp hP)
  exact ⟨IsPolynomialRingsExistsPred146, fun u hu => hY u hu (complex_analytic_ne_zero_lem_80 u)⟩

theorem tendsto_ne_lem_14 (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (tendsto_eq_lem_64 N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem complex_analytic_eventually_lem_10 (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (h_step_hyp_9938 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, combinatoricsGraphDef_132, h_ne_zero_hyp_412, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_step_hyp_9938
  have h_eventually_hyp_30 : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := combinatoricsGraphDef_132.continuousAt.eventually_ne h_ne_zero_hyp_412
  by_cases h_eventually_hyp_194 : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h_eventually_hyp_194] with s hs
    rw [hs, zero_div]
  obtain ⟨p, matrixLinearDef_96, hua, h_step_hyp_33112, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_eventually_hyp_194
  have h_eventually_hyp_24 : ∀ᶠ s in 𝓝 (0 : ℂ), matrixLinearDef_96 s ≠ 0 := hua.continuousAt.eventually_ne h_step_hyp_33112
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * matrixLinearDef_96 s / ub s, ((analyticAt_id.pow d).mul hua).div combinatoricsGraphDef_132 h_ne_zero_hyp_412, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_eventually_hyp_30,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h_eq_hyp_1048 : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / matrixLinearDef_96 s, ((analyticAt_id.pow (d + 1)).mul combinatoricsGraphDef_132).div hua
      h_step_hyp_33112, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_eventually_hyp_30,
      nhdsWithin_le_nhds h_eventually_hyp_24, self_mem_nhdsWithin] with s h1 h2 h3 h_eq_hyp_9622 h4
    have h_eq_hyp_1048 : s ≠ 0 := h4
    refine ⟨by simp [h_eq_hyp_1048, h3, h_eq_hyp_9622], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem core_arithmetic_eq_of_cont_lem_2 (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ schemesCurvesDef_408 : ℂ → ℂ, AnalyticAt ℂ schemesCurvesDef_408 0 ∧ ∀ᶠ s in 𝓝 0, complexAnalyticDef_42 (schemesCurvesDef_408 s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold complexAnalyticDef_42
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem abs_lt_lem_74 : IsOpen MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im

theorem complex_analytic_eq_lem_296 : IsPreconnected MatrixLinearNs4 := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = MatrixLinearNs4 := by
    ext w
    simp [MatrixLinearNs4]
  rwa [e] at h

theorem complex_analytic_eventually_lem_14 (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem complex_analytic_le_lem_16 (hJ1 : ConvexMeasureNs1344) (hJ2 : CoreArithmeticNs820) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : CoreArithmeticNs16), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ IsPolynomialRingsExistsPred146 : ℝ,
      ∀ u : ℂ, IsPolynomialRingsExistsPred146 ≤ u.im → L (complexAnalyticDef_42 u ^ ((e * m : ℕ+) : ℕ)) = artinGaloisDef_834 ((e' : ℂ) * u + polynomial_rings_eq_lem_74 φ (complexAnalyticDef_42 u)) := by
  obtain ⟨h_lt_hyp_930, h_le_hyp_8702⟩ := hJ2 (y 0)
  set z0 : ℂ := (h_lt_hyp_930 : ℂ) with h_step_hyp_60298
  have h_step_hyp_21172 : z0 ∈ MatrixLinearNs4 := by
    show 0 < (h_lt_hyp_930 : ℂ).im
    simpa using h_lt_hyp_930.im_pos
  have hAn : AnalyticOnNhd ℂ artinGaloisDef_834 MatrixLinearNs4 := hJ1.1.1.analyticOnNhd abs_lt_lem_74
  have h_step_hyp_36512 : artinGaloisDef_834 z0 = y 0 := by rw [h_step_hyp_60298, norm_iff_lem_6, h_le_hyp_8702]
  have hH : AnalyticAt ℂ (fun t => artinGaloisDef_834 (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 h_step_hyp_21172).comp_of_eq h1 (by simp)).sub analyticAt_const
  have h_ne_zero_hyp_280 : artinGaloisDef_834 (z0 + 0) - y 0 = 0 := by rw [add_zero, h_step_hyp_36512, sub_self]
  have coeff_ne_zero_of_val_lem : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), artinGaloisDef_834 (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : artinGaloisDef_834 =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have h_zmod_eq_hyp_14 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const complex_analytic_eq_lem_296
      h_step_hyp_21172 matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨IsPolynomialRingsExistsPred146, C, hY⟩ := hJ1.2.2.2.2.2
    set artinGaloisDef_864 : ℝ := max (max IsPolynomialRingsExistsPred146 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : IsPolynomialRingsExistsPred146 ≤ artinGaloisDef_864 := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ artinGaloisDef_864 := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ artinGaloisDef_864 := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((artinGaloisDef_864 : ℂ) * Complex.I) ∈ MatrixLinearNs4 := by
      show 0 < ((artinGaloisDef_864 : ℂ) * Complex.I).im
      rw [complex_analytic_eventually_lem_14]
      linarith
    have hb := (hY ((artinGaloisDef_864 : ℂ) * Complex.I) (by rw [complex_analytic_eventually_lem_14]; exact h1)).2
    rw [h_zmod_eq_hyp_14 hmem, complex_analytic_eventually_lem_14] at hb
    linarith
  obtain ⟨m0, ψ, hψ, h_ne_zero_hyp_1598, hcomp⟩ := core_arithmetic_eventually_lem_50 (fun t => artinGaloisDef_834 (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) h_ne_zero_hyp_280 (sub_self _) coeff_ne_zero_of_val_lem
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (core_arithmetic_eq_lem_23764 ψ hψ m (PNat.ne_zero m))
  refine ⟨0, coreArithmeticDef_1240 _ hφ, Or.inr ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_8304]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), h_ne_zero_hyp_1598, add_zero]
    exact h_step_hyp_21172
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = artinGaloisDef_834 (polynomial_rings_eq_lem_74 (coreArithmeticDef_1240 _ hφ) s) := by
    filter_upwards [(tendsto_ne_lem_14 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (core_arithmetic_eq_lem_16760 _ hφ),
      nhdsWithin_le_nhds ((tendsto_eq_lem_64 (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨IsPolynomialRingsExistsPred146, h_mem_hyp_2608⟩ := complex_analytic_le_lem_30 hP
  refine ⟨IsPolynomialRingsExistsPred146, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact h_mem_hyp_2608 u hu

theorem complex_analytic_le_lem_60 (hJ1 : ConvexMeasureNs1344) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : CoreArithmeticNs16), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ IsPolynomialRingsExistsPred146 : ℝ,
      ∀ u : ℂ, IsPolynomialRingsExistsPred146 ≤ u.im → L (complexAnalyticDef_42 u ^ ((e * m : ℕ+) : ℕ)) = artinGaloisDef_834 ((e' : ℂ) * u + polynomial_rings_eq_lem_74 φ (complexAnalyticDef_42 u)) := by
  have h_step_hyp_35842 : AnalyticAt ℂ convexMeasureDef_844 0 := hJ1.2.2.2.1
  have hI0 : convexMeasureDef_844 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨IsPolynomialRingsExistsPred146, C, hY⟩ := hJ1.2.2.2.2.2
  have coeff_ne_zero_of_val_lem : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), convexMeasureDef_844 z = 0 := by
    intro hz
    obtain ⟨MatrixLinearNs1718, h_le_hyp_11368⟩ := complex_analytic_le_lem hz
    have h1 : IsPolynomialRingsExistsPred146 ≤ ((max IsPolynomialRingsExistsPred146 MatrixLinearNs1718 : ℝ) * Complex.I : ℂ).im := by
      rw [complex_analytic_eventually_lem_14]; exact le_max_left _ _
    have h2 : MatrixLinearNs1718 ≤ ((max IsPolynomialRingsExistsPred146 MatrixLinearNs1718 : ℝ) * Complex.I : ℂ).im := by
      rw [complex_analytic_eventually_lem_14]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [h_le_hyp_11368 _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, h_ne_zero_hyp_1598, hcomp⟩ := core_arithmetic_eventually_lem_50 convexMeasureDef_844 y h_step_hyp_35842 hy hI0 hy0 coeff_ne_zero_of_val_lem
  have h_eventually_hyp_120 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (tendsto_ne_lem_14 _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, h_step_hyp_44190⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_eventually_hyp_120
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := h_step_hyp_44190.self_of_nhds
    rw [h_ne_zero_hyp_1598, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨schemesCurvesDef_408, h_ne_zero_hyp_34, hee⟩ := core_arithmetic_eq_of_cont_lem_2 w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => schemesCurvesDef_408 (s ^ (m : ℕ))) 0 := core_arithmetic_eq_lem_23764 schemesCurvesDef_408 h_ne_zero_hyp_34 m hm
  refine ⟨k * m, coreArithmeticDef_1240 _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖schemesCurvesDef_408 0‖ + 1 with hB
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖schemesCurvesDef_408 t‖ < B :=
    h_ne_zero_hyp_34.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := tendsto_eq_lem_64 (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      polynomial_rings_eq_lem_74 (coreArithmeticDef_1240 _ hφ) s = schemesCurvesDef_408 (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      complexAnalyticDef_42 (schemesCurvesDef_408 (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      convexMeasureDef_844 (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖schemesCurvesDef_408 (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (core_arithmetic_eq_lem_16760 _ hφ), nhdsWithin_le_nhds (hTm.eventually h_step_hyp_44190),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (tendsto_ne_lem_14 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually supp_coeff_le_of_mvpoly_poly_lem_80)] with s h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
    exact ⟨h1, h2, h3, h4, h5.2, core_arithmetic_eq_lem_23628⟩
  obtain ⟨MatrixLinearNs1718, h_le_hyp_11368⟩ := complex_analytic_le_lem_30 hP
  refine ⟨max (max MatrixLinearNs1718 0) (IsPolynomialRingsExistsPred146 + B), fun u hu => ?_⟩
  have hu1 : MatrixLinearNs1718 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : IsPolynomialRingsExistsPred146 + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h_le_hyp_11368 u hu1
  set q := complexAnalyticDef_42 u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + polynomial_rings_eq_lem_74 (coreArithmeticDef_1240 _ hφ) q with hz
  have h_step_hyp_17206 : complexAnalyticDef_42 z = ψ (q ^ (m : ℕ)) := by
    rw [hz, tensor_liouville_eq_lem_242, complex_analytic_eventually_lem_38, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have h_step_hyp_61528 : IsPolynomialRingsExistsPred146 ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (schemesCurvesDef_408 (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have matrix_linear_eq_lem_9940 : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have matrix_linear_eq_lem_662 : -‖schemesCurvesDef_408 (q ^ (m : ℕ))‖ ≤ (schemesCurvesDef_408 (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z h_step_hyp_61528).1
  rw [h_step_hyp_17206, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem complex_analytic_eq_lem_540 (hJ1 : ConvexMeasureNs1344) (hJ2 : CoreArithmeticNs820) : IsCombinatoricsGraphExistsPred12 := by
  intro a b hb
  obtain ⟨a', ha', matrix_eq_lem_2288, -⟩ := core_arithmetic_exists_of_abs_lem a
  obtain ⟨b', hb', hfb, -⟩ := core_arithmetic_exists_of_abs_lem b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), polynomial_rings_eq_lem_74 a s / polynomial_rings_eq_lem_74 b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds matrix_eq_lem_2288, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases complex_analytic_eventually_lem_10 a' b' ha' hb' (core_arithmetic_eventually_lem_100 b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine complex_analytic_le_lem_16 hJ1 hJ2 (fun s => polynomial_rings_eq_lem_74 a s / polynomial_rings_eq_lem_74 b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine complex_analytic_le_lem_60 hJ1 (fun s => polynomial_rings_eq_lem_74 a s / polynomial_rings_eq_lem_74 b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end ComplexAnalyticNs142

theorem complex_analytic_eq_lem_396 (hJ1 : ConvexMeasureNs1344) (hJ2 : CoreArithmeticNs820) : IsCombinatoricsGraphExistsPred12 := ComplexAnalyticNs142.complex_analytic_eq_lem_540 hJ1 hJ2

theorem complex_analytic_eq_lem_114 (hJ1 : ConvexMeasureNs1344) (hJ2 : CoreArithmeticNs820) : MatrixLinearNs1854 := ⟨core_arithmetic_eq_lem_9808, complex_analytic_eq_lem_396 hJ1 hJ2⟩

theorem complex_analytic_eq_lem_798 : IsCombinatoricsGraphExistsPred12 := complex_analytic_eq_lem_396 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860 PolynomialRingsNs360.J.matrix_linear_mem_lem_374

theorem complex_analytic_eq_lem_520 : MatrixLinearNs1854 := complex_analytic_eq_lem_114 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860 PolynomialRingsNs360.J.matrix_linear_mem_lem_374

end

end PolynomialRingsNs360.P
