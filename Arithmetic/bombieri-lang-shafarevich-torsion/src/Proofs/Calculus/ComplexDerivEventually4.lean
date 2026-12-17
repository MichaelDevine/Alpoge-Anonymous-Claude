import Mathlib
import Proofs.Calculus.ComplexDerivDist7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.ComplexDerivNs5

open Metric Filter Function Complex

noncomputable def aux_decl_793 (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem of_complex_lem_746 (f : ℂ → ℂ) (hper : ∀ u ∈ aux_sym_1422.AuxNs14, f (u + 1) = f u) :
    Periodic (aux_decl_793 f) 1 := by
  intro u
  have aux_sym_6739 : (u + 1).im = u.im := by simp
  unfold aux_decl_793
  rw [aux_sym_6739]
  split_ifs with h
  · exact hper u h
  · rfl

theorem eq_of_complex_lem_780 (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ aux_sym_1422.AuxNs14) : aux_decl_793 f u = f u := by
  have h : 0 < u.im := hu
  simp [aux_decl_793, h]

theorem complex_deriv_lem_192 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f aux_sym_1422.AuxNs14) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (aux_decl_793 f) u := by
  have hopen : IsOpen aux_sym_1422.AuxNs14 := isOpen_lt continuous_const Complex.continuous_im
  have hmem : aux_sym_1422.AuxNs14 ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v aux_sym_6589
  exact eq_of_complex_lem_780 f aux_sym_6589

theorem norm_le_of_complex_lem_123 (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ aux_sym_1422.AuxNs14, f (u + 1) = f u)
    (hb : ∀ u ∈ aux_sym_1422.AuxNs14, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖aux_decl_793 f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := of_complex_lem_746 f hper
    have e1 : aux_decl_793 f (u - (⌊u.re⌋ : ℤ) * 1) = aux_decl_793 f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have aux_sym_6589 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have h_step_5631 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ aux_sym_1422.AuxNs14 := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [aux_sym_6589]; exact h
    rw [eq_of_complex_lem_780 f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [h_step_5631, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [aux_decl_793, h]

end aux_sym_1422.I.ComplexDerivNs5

namespace aux_sym_1422.I

open Metric Filter Function Complex aux_sym_1422.I.ComplexDerivNs5

theorem aux_lem_9961 : aux_sym_1422.I.AuxNs4471.complexDerivDistDef_11 := by
  intro f K hf hper hb
  have hp := of_complex_lem_746 f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have h_step_17155 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (aux_decl_793 f) z := by
    filter_upwards [h_step_17155] with z hz
    exact complex_deriv_lem_192 f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (aux_decl_793 f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using norm_le_of_complex_lem_123 f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (aux_decl_793 f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have aux_sym_1386 : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases aux_sym_2439 : q = 0
    · subst aux_sym_2439
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have aux_sym_6739 : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have aux_sym_5417 : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr aux_sym_2439) aux_sym_1386
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero aux_sym_2439
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (complex_deriv_lem_192 f hf aux_sym_6739)
  · intro u hu
    rw [aux_sym_1422.eq_of_complex_lem_73, Periodic.eq_cuspFunction one_ne_zero hp, eq_of_complex_lem_780 f hu]

end aux_sym_1422.I
