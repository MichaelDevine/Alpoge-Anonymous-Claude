import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs4012Sum188

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

open Complex Set Filter Topology Metric

theorem core_arithmetic_eq_lem_20454 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsDiffOnDiffExpLePred4 := by
  intro φ Y M ε n hodd h_le_hyp_15186 hε hd hper hM coreArithmeticDef_2740 t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h_le_hyp_15186
  have prop_fld_1538 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have h_step_hyp_53996 : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← h_step_hyp_53996]; exact subset_closure
  have h_step_hyp_19510 : Differentiable ℂ (sumDef_414 φ p n) := by unfold sumDef_414 sumDef_188; fun_prop
  have artin_galois_eq_lem_3870 : Differentiable ℂ (coreArithmeticDef_2484 n) := fun z => (has_deriv_prop_lem_6 n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - sumDef_414 φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub h_step_hyp_19510.differentiableOn
  have matrix_linear_mem_lem_2216 : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [h_step_hyp_53996, hg]; exact hd.continuousOn.sub h_step_hyp_19510.continuous.continuousOn
  have h_step_hyp_52112 : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [core_arithmetic_lt_lem_370, hper w hw]
  have h_step_hyp_32854 : ∀ z, coreArithmeticDef_2484 n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (core_arithmetic_eq_zero_of_abs_lem φ hp hY.le hper hz).1
  have h_mem_hyp_1992 : ∀ z, coreArithmeticDef_2484 n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (core_arithmetic_eq_zero_of_abs_lem φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have witt_subspace_eq_zero_lem_174 : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, coreArithmeticDef_2484 n z = 0 → g z = 0 ∧ deriv (coreArithmeticDef_2484 n) z ≠ 0 :=
    fun z _ hz => ⟨h_step_hyp_32854 z hz, deriv_ne_zero_lem_52 hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → coreArithmeticDef_2484 n z ≠ 0 :=
    fun z _ hz h0 => hz (h_mem_hyp_1992 z h0)
  have h_step_hyp_8570 := core_arithmetic_prop_of_diff_on_diff_lem hUo hgd artin_galois_eq_lem_3870 matrix_linear_mem_lem_2216 witt_subspace_eq_zero_lem_174 hout
  have hcont : ContinuousOn (mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n)) {t : ℂ | |t.im| ≤ Y} := h_step_hyp_53996 ▸ h_step_hyp_8570.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) (u + 1) = - mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) u := by
    intro u hu
    by_cases hs0 : coreArithmeticDef_2484 n u = 0
    · have h_eq_hyp_4496 := h_mem_hyp_1992 u hs0
      have hs1 : coreArithmeticDef_2484 n (u + 1) = 0 := by rw [deriv_eq_lem_754 hp, hs0, neg_zero]
      rw [deriv_eq_lem_484 hs1, deriv_eq_lem_484 hs0]
      have matrix_linear_eq_lem_5466 : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds h_eq_hyp_4496] with x hx
        exact h_step_hyp_52112 x (hUS hx)
      rw [matrix_linear_eq_lem_5466, deriv_eq_lem_632 hp, div_neg]
    · have hs1 : coreArithmeticDef_2484 n (u + 1) ≠ 0 := by rw [deriv_eq_lem_754 hp]; exact neg_ne_zero.2 hs0
      rw [deriv_eq_zero_lem_118 hs1, deriv_eq_zero_lem_118 hs0,           h_step_hyp_52112 u hu, deriv_eq_lem_754 hp, div_neg]
  have h_step_hyp_48194 : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) (u + m)‖ = ‖mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨AlgClosureLoc6, h_le_hyp_9416⟩ : ∃ AlgClosureLoc6 : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) z‖ ≤ AlgClosureLoc6 := by
    have h_step_hyp_15988 : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have h_step_hyp_3592 : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + Y)).subset ?_
      intro z hz
      simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz.1.2⟩
      have h2 : |z.im| ≤ Y := abs_le.2 hz.2
      linarith
    exact h_step_hyp_3592.exists_bound_of_continuousOn (hcont.mono h_step_hyp_15988)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) z‖ ≤ AlgClosureLoc6 := by
    intro z hz
    have h_step_hyp_21172 : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have h_abs_hyp_132 : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, h_step_hyp_48194 m _ h_abs_hyp_132]; exact h_le_hyp_9416 _ h_step_hyp_21172
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← h_step_hyp_48194 m z hz, ← this]; exact h_le_hyp_9416 _ h_step_hyp_21172
  have h_coeff_eq_hyp_48 : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have h_step_hyp_21574 : ∀ z : ℂ, |z.im| = Y →
      ‖mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := norm_abs_le_lem_2 n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos h_coeff_eq_hyp_48]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos h_coeff_eq_hyp_48]
    rw [habs] at polynomial_rings_le_of_mvpoly_poly_lem_152
    have hs0 : coreArithmeticDef_2484 n z ≠ 0 := by intro h0; rw [h0, norm_zero] at polynomial_rings_le_of_mvpoly_poly_lem_152; linarith
    rw [deriv_eq_zero_lem_118 hs0, norm_div]
    have h_ne_zero_hyp_186 : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (sumDef_414 φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := exp_norm_abs_le_lem_12 φ hp coreArithmeticDef_2740 z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) h_ne_zero_hyp_186
    rw [div_le_div_iff₀ (by linarith) h_coeff_eq_hyp_48]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) h_step_hyp_8570 ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound AlgClosureLoc6 ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact h_step_hyp_21574 w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact h_step_hyp_21574 w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans h_le_hyp_15186
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have h_step_hyp_27416 : φ t = sumDef_414 φ p n t + coreArithmeticDef_2484 n t * mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) t := by
    rw [diff_on_diff_deriv_ne_zero_lem (h_step_hyp_32854 t), hg]; ring
  have h_step_hyp_45786 : ‖sumDef_414 φ p n t‖ ≤ 24 * n * ε := by
    refine (exp_norm_abs_le_lem_12 φ hp coreArithmeticDef_2740 t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := exp_lt_lem_12
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖coreArithmeticDef_2484 n t‖ ≤ 12 := by
    refine (norm_le_lem_832 n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) core_arithmetic_le_lem_3688)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have h_eq_hyp_7622 := hPL t htS
  rw [h_step_hyp_27416]
  calc ‖sumDef_414 φ p n t + coreArithmeticDef_2484 n t * mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) t‖
      ≤ ‖sumDef_414 φ p n t‖ + ‖coreArithmeticDef_2484 n t‖ * ‖mvpoly_poly_ne_zero_lem_320 g (coreArithmeticDef_2484 n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add h_step_hyp_45786 (mul_le_mul hst h_eq_hyp_7622 (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem core_arithmetic_eq_lem_15630 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsDiffOnDiffExpLePred4 := AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012.core_arithmetic_eq_lem_20454

end AbelianHeightsNs446.MatrixLinearNs1640
