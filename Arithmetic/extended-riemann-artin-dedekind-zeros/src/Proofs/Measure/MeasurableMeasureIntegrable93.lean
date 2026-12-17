module

public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasurableMeasureIntegrableLe66
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3096

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [aux_sym_7861 L]

theorem aux_lem_19987 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) : IsProbabilityMeasure x.aux_decl_3 := by
  refine ⟨?_⟩
  have h := aux_sym_6440.aux_eq_lem_8542 x
  rw [hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem aux_le_lem_7924 (hm : aux_sym_127 L = 1) {x : aux_sym_6440 L} {M : ℝ} (h : aux_sym_740 x M) :
    ∀ᵐ t ∂x.aux_decl_3, |t| ≤ M := by
  obtain ⟨hlo, hhi⟩ := h
  have h_step_37939 : x.aux_decl_3 (Set.Iio (-M)) = 0 := by
    have e := aux_sym_6440.aux_eq_lem_10225 x (-M)
    rw [hlo, show val (⊤ : L) = aux_sym_127 L from rfl, sub_self] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_step_5086 : ∀ a > M, x.aux_decl_3 (Set.Ici a) = 0 := by
    intro a ha
    have e := aux_sym_6440.aux_eq_lem_3850 x a
    rw [hhi a ha, aux_sym_7861.val_bot] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_step_28745 : x.aux_decl_3 (Set.Ioi M) = 0 := by
    have hU : Set.Ioi M = ⋃ n : ℕ, Set.Ici (M + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null fun n => h_step_5086 _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_union_null h_step_37939 h_step_28745)
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h' | h'
  · exact Or.inr h'
  · exact Or.inl (show t < -M by linarith)

theorem integral_eq_lem_53 (x : aux_sym_6440 L) : ∫ t, t ∂x.aux_decl_3 = x.aux_sym_181 := by
  rw [aux_sym_6440.integral_eq_lem_109 x x, ← aux_sym_6440.aux_eq_lem_11641 x x,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]

theorem dist_exp_le_of_integral_lem (hm : aux_sym_127 L = 1) {x : aux_sym_6440 L} {M s K : ℝ} (hM : aux_sym_740 x M) (hs : 0 < s)
    (hp : ∫ t, Real.exp (s * t) ∂x.aux_decl_3 ≤ K) (hn : ∫ t, Real.exp (-s * t) ∂x.aux_decl_3 ≤ K) (T : ℝ≥0) :
    dist x (x.aux_decl_133 T) ^ 2 ≤ M ^ 2 * (2 * K * Real.exp (-(s * T))) := by
  haveI := aux_lem_19987 hm x
  have aux_sym_7917 := aux_le_lem_7924 hm hM
  rw [aux_sym_6440.integral_dist_eq_of_nnreal_lem]
  have hT : (0 : ℝ) ≤ T := T.2
  have h_step_15621 : ∀ r : ℝ, Integrable (fun a : ℝ => Real.exp (r * a)) x.aux_decl_3 := fun r =>
    (integrable_const (Real.exp (|r| * M))).mono'
      (by fun_prop : Measurable fun a : ℝ => Real.exp (r * a)).aestronglyMeasurable (by
        filter_upwards [aux_sym_7917] with a ha
        rw [Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have hL : Integrable (fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2) x.aux_decl_3 :=
    (integrable_const (M ^ 2)).mono' (by fun_prop : Measurable fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2).aestronglyMeasurable (by
      filter_upwards [aux_sym_7917] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [abs_nonneg a]) (le_trans (abs_nonneg a) ha)) 2)
  have h_step_2030 : ∀ᵐ a ∂x.aux_decl_3, (max (|a| - (T : ℝ)) 0) ^ 2 ≤
      M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
    filter_upwards [aux_sym_7917] with a ha
    rcases le_or_gt (|a|) (T : ℝ) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by positivity
      simpa using this
    · rw [max_eq_left (by linarith)]
      have h0 : 0 ≤ |a| - (T : ℝ) := by linarith
      have h1 : (|a| - (T : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have he : Real.exp (s * |a|) ≤ Real.exp (s * a) + Real.exp (-s * a) := by
        rcases le_total 0 a with h' | h'
        · rw [abs_of_nonneg h']
          linarith [Real.exp_pos (-s * a)]
        · rw [abs_of_nonpos h', show s * -a = -s * a by ring]
          linarith [Real.exp_pos (s * a)]
      have h2 : 1 ≤ Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
        calc (1 : ℝ) ≤ Real.exp (-(s * T)) * Real.exp (s * |a|) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
      rw [mul_one] at h3
      linarith [h1, h3, show M ^ 2 * (Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a))) =
        M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) by ring]
  calc ∫ a, (max (|a| - (T : ℝ)) 0) ^ 2 ∂x.aux_decl_3
        ≤ ∫ a, M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) ∂x.aux_decl_3 :=
          integral_mono_ae hL (((h_step_15621 s).add (h_step_15621 (-s))).const_mul _) h_step_2030
    _ = M ^ 2 * Real.exp (-(s * T)) * (∫ a, Real.exp (s * a) ∂x.aux_decl_3 + ∫ a, Real.exp (-s * a) ∂x.aux_decl_3) := by
          rw [integral_const_mul, integral_add (h_step_15621 s) (h_step_15621 (-s))]
    _ ≤ M ^ 2 * Real.exp (-(s * T)) * (K + K) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = M ^ 2 * (2 * K * Real.exp (-(s * T))) := by ring

end aux_sym_10207.AuxNs3096
