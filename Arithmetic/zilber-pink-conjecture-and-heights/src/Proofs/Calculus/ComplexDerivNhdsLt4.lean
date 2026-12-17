module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace aux_sym_9833

open Complex Filter Topology Set

theorem complex_lt_lem_5 (a : ℝ) : IsOpen {w : ℂ | a < w.re} :=
  isOpen_lt continuous_const continuous_re

theorem complex_lt_of_deriv_lem {f g : ℂ → ℂ} {a : ℝ} (ha : a < 1)
    (hf : DifferentiableOn ℂ f {w : ℂ | a < w.re}) (hg : DifferentiableOn ℂ g {w : ℂ | a < w.re})
    (hfg : ∀ w : ℂ, 1 < w.re → f w = g w) : EqOn f g {w : ℂ | a < w.re} := by
  have h2 : (2 : ℂ) ∈ {w : ℂ | a < w.re} := by
    simp only [mem_ofPred_eq, re_ofNat]
    linarith
  refine (hf.analyticOnNhd (complex_lt_lem_5 a)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (complex_lt_lem_5 a)) (convex_halfSpace_re_gt a).isPreconnected h2 ?_
  filter_upwards [(complex_lt_lem_5 1).mem_nhds (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})]
    with w hw using hfg w hw

theorem lt_of_complex_lem_24 {w : ℂ} (hw : 1 / 2 < w.re) :
    0 < max (1 / 4 : ℝ) (3 / 4 - w.re / 2) ∧ max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < 1 / 2 ∧
      1 - max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < w.re := by
  refine ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), ?_⟩
  have := le_max_right (1 / 4 : ℝ) (3 / 4 - w.re / 2)
  linarith

theorem complex_deriv_lt_lem {F : ℂ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w := by
  choose! G h_step_43943 h_step_52251 using h
  set d : ℂ → ℝ := fun w => max (1 / 4 : ℝ) (3 / 4 - w.re / 2) with hd
  have h_step_43093 : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < 1 / 2 → 0 < δ₂ → δ₂ < 1 / 2 →
      EqOn (G δ₁) (G δ₂) {w : ℂ | 1 - min δ₁ δ₂ < w.re} := by
    intro δ₁ δ₂ h₁ h₁' h₂ h₂'
    refine complex_lt_of_deriv_lem (by linarith [lt_min h₁ h₂])
      ((h_step_43943 δ₁ h₁ h₁').mono fun w hw => ?_) ((h_step_43943 δ₂ h₂ h₂').mono fun w hw => ?_)
      fun w hw => (h_step_52251 δ₁ h₁ h₁' w hw).trans (h_step_52251 δ₂ h₂ h₂' w hw).symm
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_left δ₁ δ₂]
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_right δ₁ δ₂]
  refine ⟨fun w => G (d w) w, fun w₀ hw₀ => ?_, fun w hw => ?_⟩
  · have h_step_16851 : 1 / 2 < w₀.re := hw₀
    obtain ⟨h0, h1, h2⟩ := lt_of_complex_lem_24 h_step_16851
    have hopen : IsOpen ({w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re}) :=
      (complex_lt_lem_5 _).inter (complex_lt_lem_5 _)
    have hmem : w₀ ∈ {w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re} := ⟨h2, h_step_16851⟩
    have heq : (fun w => G (d w) w) =ᶠ[𝓝 w₀] G (d w₀) := by
      filter_upwards [hopen.mem_nhds hmem] with w ⟨hw1, aux_sym_5848⟩
      obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_5555⟩ := lt_of_complex_lem_24 aux_sym_5848
      refine h_step_43093 (d w) (d w₀) aux_sym_5270 aux_sym_5336 h0 h1 ?_
      simp only [mem_ofPred_eq]
      rcases min_choice (d w) (d w₀) with hm | hm <;> rw [hm]
      · exact aux_sym_5555
      · exact hw1
    have hda : DifferentiableAt ℂ (G (d w₀)) w₀ :=
      (h_step_43943 (d w₀) h0 h1).differentiableAt ((complex_lt_lem_5 _).mem_nhds h2)
    exact (heq.differentiableAt_iff.2 hda).differentiableWithinAt
  · have hw' : 1 / 2 < w.re := by linarith
    obtain ⟨aux_sym_5270, aux_sym_5336, -⟩ := lt_of_complex_lem_24 hw'
    exact h_step_52251 (d w) aux_sym_5270 aux_sym_5336 w hw

end aux_sym_9833
