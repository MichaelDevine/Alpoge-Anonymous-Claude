import Mathlib
import Proofs.Calculus.ComplexDerivFilter2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs6891

open Complex Set Filter Topology Metric

theorem aux_lem_26538 : aux_sym_8266.aux_sym_6392.A.complexDerivNormDef_16 := by
  intro φ Y M ε n hodd h_step_55190 hε hd hper hM aux_sym_10268 t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) h_step_55190
  have aux_sym_7333 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have h_step_47787 : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← h_step_47787]; exact subset_closure
  have h_step_17269 : Differentiable ℂ (complexFinsetSumDef_6 φ p n) := by unfold complexFinsetSumDef_6 complexExpFinsetDef; fun_prop
  have aux_sym_4289 : Differentiable ℂ (complexDef_550 n) := fun z => (complex_deriv_lem_58 n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - complexFinsetSumDef_6 φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub h_step_17269.differentiableOn
  have aux_sym_8786 : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [h_step_47787, hg]; exact hd.continuousOn.sub h_step_17269.continuous.continuousOn
  have h_step_46143 : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [aux_sym_4948, hper w hw]
  have h_step_28963 : ∀ z, complexDef_550 n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (aux_sym_2092 φ hp hY.le hper hz).1
  have h_step_25586 : ∀ z, complexDef_550 n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (aux_sym_2092 φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have aux_sym_6647 : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, complexDef_550 n z = 0 → g z = 0 ∧ deriv (complexDef_550 n) z ≠ 0 :=
    fun z _ hz => ⟨h_step_28963 z hz, deriv_ne_zero_of_complex_lem_3 hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → complexDef_550 n z ≠ 0 :=
    fun z _ hz h0 => hz (h_step_25586 z h0)
  have h_step_7549 := complex_of_deriv_continuous_lem hUo hgd aux_sym_4289 aux_sym_8786 aux_sym_6647 hout
  have hcont : ContinuousOn (aux_sym_10745 g (complexDef_550 n)) {t : ℂ | |t.im| ≤ Y} := h_step_47787 ▸ h_step_7549.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → aux_sym_10745 g (complexDef_550 n) (u + 1) = - aux_sym_10745 g (complexDef_550 n) u := by
    intro u hu
    by_cases hs0 : complexDef_550 n u = 0
    · have h_step_25903 := h_step_25586 u hs0
      have hs1 : complexDef_550 n (u + 1) = 0 := by rw [eq_of_complex_lem_945 hp, hs0, neg_zero]
      rw [deriv_eq_of_complex_lem_17 hs1, deriv_eq_of_complex_lem_17 hs0]
      have aux_sym_4448 : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds h_step_25903] with x hx
        exact h_step_46143 x (hUS hx)
      rw [aux_sym_4448, deriv_eq_of_complex_lem_23 hp, div_neg]
    · have hs1 : complexDef_550 n (u + 1) ≠ 0 := by rw [eq_of_complex_lem_945 hp]; exact neg_ne_zero.2 hs0
      rw [eq_of_complex_lem_848 hs1, eq_of_complex_lem_848 hs0,           h_step_46143 u hu, eq_of_complex_lem_945 hp, div_neg]
  have h_step_42639 : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖aux_sym_10745 g (complexDef_550 n) (u + m)‖ = ‖aux_sym_10745 g (complexDef_550 n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨aux_sym_7932, h_step_33515⟩ : ∃ aux_sym_7932 : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖aux_sym_10745 g (complexDef_550 n) z‖ ≤ aux_sym_7932 := by
    have h_step_14108 : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have h_step_3154 : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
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
    exact h_step_3154.exists_bound_of_continuousOn (hcont.mono h_step_14108)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖aux_sym_10745 g (complexDef_550 n) z‖ ≤ aux_sym_7932 := by
    intro z hz
    have h_step_18726 : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have h_step_43052 : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, h_step_42639 m _ h_step_43052]; exact h_step_33515 _ h_step_18726
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← h_step_42639 m z hz, ← this]; exact h_step_33515 _ h_step_18726
  have h_step_45126 : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have h_step_19076 : ∀ z : ℂ, |z.im| = Y →
      ‖aux_sym_10745 g (complexDef_550 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have aux_sym_8976 := norm_le_of_complex_lem_6 n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos h_step_45126]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos h_step_45126]
    rw [habs] at aux_sym_8976
    have hs0 : complexDef_550 n z ≠ 0 := by intro h0; rw [h0, norm_zero] at aux_sym_8976; linarith
    rw [eq_of_complex_lem_848 hs0, norm_div]
    have h_step_5611 : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (complexFinsetSumDef_6 φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := norm_exp_le_of_complex_lem_17 φ hp aux_sym_10268 z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) h_step_5611
    rw [div_le_div_iff₀ (by linarith) h_step_45126]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left aux_sym_8976 hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖aux_sym_10745 g (complexDef_550 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) h_step_7549 ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound aux_sym_7932 ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact h_step_19076 w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact h_step_19076 w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans h_step_55190
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have h_step_24246 : φ t = complexFinsetSumDef_6 φ p n t + complexDef_550 n t * aux_sym_10745 g (complexDef_550 n) t := by
    rw [eq_of_complex_lem_631 (h_step_28963 t), hg]; ring
  have h_step_40429 : ‖complexFinsetSumDef_6 φ p n t‖ ≤ 24 * n * ε := by
    refine (norm_exp_le_of_complex_lem_17 φ hp aux_sym_10268 t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := exp_lt_lem_7
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖complexDef_550 n t‖ ≤ 12 := by
    refine (norm_le_of_complex_lem_135 n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) aux_le_lem_5635)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have h_step_43670 := hPL t htS
  rw [h_step_24246]
  calc ‖complexFinsetSumDef_6 φ p n t + complexDef_550 n t * aux_sym_10745 g (complexDef_550 n) t‖
      ≤ ‖complexFinsetSumDef_6 φ p n t‖ + ‖complexDef_550 n t‖ * ‖aux_sym_10745 g (complexDef_550 n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add h_step_40429 (mul_le_mul hst h_step_43670 (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end aux_sym_8266.aux_sym_6392.AuxNs6891

namespace aux_sym_8266.aux_sym_6392

theorem aux_lem_20209 : aux_sym_8266.aux_sym_6392.A.complexDerivNormDef_16 := aux_sym_8266.aux_sym_6392.AuxNs6891.aux_lem_26538

end aux_sym_8266.aux_sym_6392
