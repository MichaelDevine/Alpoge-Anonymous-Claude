module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
noncomputable section
namespace aux_sym_9833.aux_sym_7357

def aux_sym_113 (xH xU aux_sym_2846 : ℝ) : ℝ := max (min xH 1 + min xU 1 + min aux_sym_2846 1 - 2) 0

theorem aux_le_lem_10589 (xH xU aux_sym_2846 : ℝ) : 0 ≤ aux_sym_113 xH xU aux_sym_2846 := le_max_right _ _

theorem aux_le_lem_10147 (xH xU aux_sym_2846 : ℝ) : aux_sym_113 xH xU aux_sym_2846 ≤ 1 := by
  unfold aux_sym_113
  refine max_le ?_ zero_le_one
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_right aux_sym_2846 1]

theorem aux_le_lem_817 {xH : ℝ} (h : xH ≤ 0) (xU aux_sym_2846 : ℝ) : aux_sym_113 xH xU aux_sym_2846 ≤ 0 := by
  unfold aux_sym_113
  refine max_le ?_ le_rfl
  linarith [min_le_left xH 1, min_le_right xU 1, min_le_right aux_sym_2846 1]

theorem aux_le_lem_2383 (xH : ℝ) {xU : ℝ} (h : xU ≤ 0) (aux_sym_2846 : ℝ) : aux_sym_113 xH xU aux_sym_2846 ≤ 0 := by
  unfold aux_sym_113
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_left xU 1, min_le_right aux_sym_2846 1]

theorem aux_le_lem_10653 (xH xU : ℝ) {aux_sym_2846 : ℝ} (h : aux_sym_2846 ≤ 0) : aux_sym_113 xH xU aux_sym_2846 ≤ 0 := by
  unfold aux_sym_113
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_left aux_sym_2846 1]

theorem aux_eq_lem_7629 {xH xU aux_sym_2846 : ℝ} (hH : 1 ≤ xH) (hU : 1 ≤ xU) (hL : 1 ≤ aux_sym_2846) : aux_sym_113 xH xU aux_sym_2846 = 1 := by
  unfold aux_sym_113
  rw [min_eq_right hH, min_eq_right hU, min_eq_right hL]
  norm_num

theorem integrable_integral_le_of_measurable_lem {lo hi de : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_step_35206 : de ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : Measurable f) (aux_sym_3145 : ∀ μ, 0 < μ → 0 ≤ f μ ∧ f μ ≤ 1)
    (hout : ∀ μ, 0 < μ → μ ∉ Set.Ioo lo hi → f μ = 0)
    (aux_sym_7472 : ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), f μ = 0) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) ∧ ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ 3 * de := by
  have hhi : 0 < hi := hlo.trans hlh
  have h_step_40953 : 0 < 1 - de := by linarith
  have hB0 : 0 < hi * (1 - de) := mul_pos hhi h_step_40953
  set A := Set.Icc lo (lo * (1 + de)) with hA
  set B := Set.Icc (hi * (1 - de)) hi with hB
  set g : ℝ → ℝ := fun μ => A.indicator (fun _ => 1 / lo) μ + B.indicator (fun _ => 1 / (hi * (1 - de))) μ
    with hg
  have hgA : Integrable (A.indicator fun _ => 1 / lo) :=
    (integrableOn_const (s := A) (C := 1 / lo) (by simp [hA, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgB : Integrable (B.indicator fun _ => 1 / (hi * (1 - de))) :=
    (integrableOn_const (s := B) (C := 1 / (hi * (1 - de))) (by simp [hB, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgi : Integrable g := hgA.add hgB
  have hg0 : ∀ μ, 0 ≤ g μ := by
    intro μ
    simp only [hg]
    have := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de))) (fun _ _ => (one_div_pos.2 hB0).le) μ
    linarith
  have aux_sym_7917 : ∀ μ, 0 < μ → 0 ≤ f μ / μ ∧ f μ / μ ≤ g μ := by
    intro μ hμ
    obtain ⟨aux_sym_706, hf1⟩ := aux_sym_3145 μ hμ
    refine ⟨div_nonneg aux_sym_706 hμ.le, ?_⟩
    by_cases hfz : f μ = 0
    · rw [hfz, zero_div]
      exact hg0 μ
    have hIoo : μ ∈ Set.Ioo lo hi := by
      by_contra hc
      exact hfz (hout μ hμ hc)
    have hnot : μ ∉ Set.Icc (lo * (1 + de)) (hi * (1 - de)) := fun hc => hfz (aux_sym_7472 μ hc)
    obtain ⟨hl, hh⟩ := hIoo
    have h_step_37854 := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have h_step_35633 := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de)))
      (fun _ _ => (one_div_pos.2 hB0).le) μ
    simp only [hg]
    rcases lt_or_ge μ (lo * (1 + de)) with h | h
    · have hmem : μ ∈ A := ⟨hl.le, h.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / lo := by
        rw [div_le_div_iff₀ hμ hlo]
        nlinarith
      linarith
    · have h' : hi * (1 - de) < μ := by
        by_contra hc
        exact hnot ⟨h, not_lt.1 hc⟩
      have hmem : μ ∈ B := ⟨h'.le, hh.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / (hi * (1 - de)) := by
        rw [div_le_div_iff₀ hμ hB0]
        nlinarith
      linarith
  have hfm : Measurable fun μ => f μ / μ := hf.div measurable_id
  have hfi : IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
    refine Integrable.mono' hgi.restrict hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    obtain ⟨h0, h1⟩ := aux_sym_7917 μ hμ
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  refine ⟨hfi, ?_⟩
  have s1 : ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ ∫ μ in Set.Ioi (0 : ℝ), g μ :=
    setIntegral_mono_on hfi hgi.integrableOn measurableSet_Ioi fun μ hμ => (aux_sym_7917 μ hμ).2
  have s2 : ∫ μ in Set.Ioi (0 : ℝ), g μ ≤ ∫ μ, g μ :=
    setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
  have aux_sym_7098 : ∫ μ, g μ = (lo * (1 + de) - lo) * (1 / lo) + (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) := by
    simp only [hg]
    rw [integral_add hgA hgB, integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by nlinarith), Real.volume_real_Icc_of_le (by nlinarith), smul_eq_mul, smul_eq_mul]
  have aux_sym_9858 : (lo * (1 + de) - lo) * (1 / lo) = de := by field_simp; ring
  have aux_sym_4813 : (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) = de / (1 - de) := by field_simp; ring
  have aux_sym_2697 : de / (1 - de) ≤ 2 * de := by
    rw [div_le_iff₀ h_step_40953]
    nlinarith
  linarith

end aux_sym_9833.aux_sym_7357
