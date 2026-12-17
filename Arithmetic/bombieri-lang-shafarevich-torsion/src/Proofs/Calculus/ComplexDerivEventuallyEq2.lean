import Mathlib
import Proofs.MvPolynomial.MvpolyComplexAnalyticLe
import Proofs.Polynomial.PolyComplexEventually
import Proofs.Analytic.ComplexAnalyticTendstoNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P.AuxNs1651

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem complex_exp_eq_lem_25 (u : ℂ) (y : ℝ) :
    aux_sym_2758 (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * aux_sym_2758 u := by
  unfold aux_sym_2758
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem exp_lem_42 {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, h_step_33655, hY⟩ := norm_le_lem_258 hε
  refine ⟨Y, h_step_33655, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [norm_eq_lem_101, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem complex_norm_eq_lem_17 (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    aux_sym_2758 (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have aux_sym_5417 : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [aux_sym_5417]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold aux_sym_2758
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem complex_norm_le_lem_30 {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, aux_sym_2758 u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, complex_norm_eq_lem_17 q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, complex_norm_eq_lem_17 q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem aux_ne_zero_lem_410 (e : ℕ+) {f : AuxStruct4} (hf : f ≠ 0) : aux_sym_5212 e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := AuxNs4916.aux_lem_93 f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_262 f (s ^ (e : ℕ)) = 0 := by
    have h0 := AuxNs4916.nhds_lem_15 e f
    rw [h] at h0
    filter_upwards [h0.symm.trans nhds_lem_12] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (AuxNs4916.complex_tendsto_lem_3 e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (AuxNs4916.eq_zero_of_nhds_lem f (hfg.trans h3))
  · have h4 := (AuxNs4916.complex_tendsto_ne_lem_5 e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, aux_sym_4074⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact aux_sym_4074 hs1

theorem aux_lem_23126 {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose aux_sym_8534 h_step_23733 using hB
  choose aux_sym_3549 h_step_3989 h_step_54076 using hY
  obtain ⟨B, hB⟩ := le_of_finset_lem_16 Finset.univ aux_sym_8534
  let s : Finset ℝ := insert 1 (Finset.univ.image aux_sym_3549)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(h_step_23733 k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact h_step_3989 k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (h_step_54076 k q hq)

def auxDef_6146 {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    AuxStruct203 n where
  e := e
  φ := φ
  B := Classical.choose hb
  aux_sym_3129 := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  fld_2935 := (Classical.choose_spec (Classical.choose_spec hb)).1
  complex_dist_fld := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem complex_deriv_le_lem_18 (φ : AuxStruct4) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ h_step_13202 : ℝ, ∀ aux_sym_2778 : ℝ, h_step_13202 ≤ aux_sym_2778 →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * aux_sym_2778) +
        aux_sym_262 φ ((Real.exp (-2 * Real.pi * aux_sym_2778) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * aux_sym_2778) +
        aux_sym_262 φ ((Real.exp (-2 * Real.pi * aux_sym_2778) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * aux_sym_2778) +
        aux_sym_262 φ ((Real.exp (-2 * Real.pi * aux_sym_2778) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := AuxNs4916.aux_lem_93 φ
  set aux_sym_6643 := aux_sym_262 φ 0 with h_step_42164
  have hw0 : aux_sym_6643 = ev φ := (AuxNs4916.aux_eq_lem_14908 φ).symm
  set δ : ℝ := if e' = 0 then aux_sym_6643.im / 2 else 1 with hδ
  have h_step_4630 : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (aux_sym_262 φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖aux_sym_262 φ x - aux_sym_6643‖ < δ := by
    have hc0 : ContinuousAt (aux_sym_262 φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds aux_sym_6643 h_step_4630)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨h_step_10923, -, h_step_52911⟩ := exp_lem_42 (lt_min hr one_pos)
  refine ⟨max h_step_10923 (|aux_sym_6643.im| + 2), fun aux_sym_2778 hy1 => ?_⟩
  set h_step_16186 := Real.exp (-2 * Real.pi * aux_sym_2778) with h_step_9817
  have h_step_36804 : h_step_16186 < min r 1 := h_step_52911 aux_sym_2778 (le_trans (le_max_left _ _) hy1)
  have h_step_22640 : 0 < h_step_16186 := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((h_step_16186 : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_step_22640]
    rw [mem_ball, dist_zero_right] at hq
    have : h_step_16186 * ‖q‖ ≤ h_step_16186 * 1 := mul_le_mul_of_nonneg_left hq.le h_step_22640.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * aux_sym_2778)‖ + ‖aux_sym_6643‖ + δ, fun q hq => ?_⟩, ⟨δ, h_step_4630, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖aux_sym_262 φ ((h_step_16186 : ℂ) * q)‖ ≤ ‖aux_sym_6643‖ + ‖aux_sym_262 φ ((h_step_16186 : ℂ) * q) - aux_sym_6643‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * aux_sym_2778) + aux_sym_262 φ ((h_step_16186 : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * aux_sym_2778)‖ + ‖aux_sym_262 φ ((h_step_16186 : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(aux_sym_262 φ ((h_step_16186 : ℂ) * q) - aux_sym_6643).im| ≤ ‖aux_sym_262 φ ((h_step_16186 : ℂ) * q) - aux_sym_6643‖ :=
      Complex.abs_im_le_norm _
    have aux_sym_6739 : ((e' : ℂ) * (Complex.I * aux_sym_2778) + aux_sym_262 φ ((h_step_16186 : ℂ) * q)).im =
        e' * aux_sym_2778 + (aux_sym_262 φ ((h_step_16186 : ℂ) * q)).im := by simp
    rw [aux_sym_6739]
    have h4 : aux_sym_6643.im - δ ≤ (aux_sym_262 φ ((h_step_16186 : ℂ) * q)).im := by
      have h5 := neg_abs_le (aux_sym_262 φ ((h_step_16186 : ℂ) * q) - aux_sym_6643).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have aux_sym_5513 : δ = aux_sym_6643.im / 2 := by simp only [hδ, if_pos he]
      rw [aux_sym_5513] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul,      zero_add]
      linarith
    · have aux_sym_5513 : δ = 1 := by simp only [hδ, if_neg he]
      rw [aux_sym_5513] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e'     := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |aux_sym_6643.im| + 2 ≤ aux_sym_2778 := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ aux_sym_2778 := by linarith [abs_nonneg aux_sym_6643.im]
      nlinarith [neg_abs_le aux_sym_6643.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end aux_sym_1422.P.AuxNs1651
