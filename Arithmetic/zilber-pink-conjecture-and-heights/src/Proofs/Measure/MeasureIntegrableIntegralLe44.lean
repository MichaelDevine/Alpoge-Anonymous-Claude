module

public import Proofs.Measure.MeasureIntegrableIntegral89

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem aux_le_lem_2777 (hG : LipschitzOnWith L G (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    |G t| ≤ |G 0| + L * t := by
  have h := hG.dist_le_mul t ht 0 (Set.mem_Ici.2 le_rfl)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht] at h
  have := abs_sub_abs_le_abs_sub (G t) (G 0)
  linarith

theorem integrable_complex_lem_16 (hG : LipschitzOnWith L G (Set.Ici 0)) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => (|G 0| + L * t) * Real.exp (-s.re * t)) (Set.Ioi 0) := by
    have h1 := exp_neg_integrableOn_Ioi 0 hs
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hs
    simp only [Real.rpow_one] at h2
    have h3 : IntegrableOn (fun t : ℝ => |G 0| * Real.exp (-s.re * t) +
        (L : ℝ) * (t * Real.exp (-s.re * t))) (Set.Ioi 0) :=
      (h1.const_mul |G 0|).add (h2.const_mul (L : ℝ))
    exact h3.congr_fun (fun t _ => by ring) measurableSet_Ioi
  refine hb.mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hG.continuousOn.mono Set.Ioi_subset_Ici_self)).mul (by fun_prop)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have aux_sym_8919 : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [aux_sym_8919]
    exact mul_le_mul_of_nonneg_right (aux_le_lem_2777 hG (le_of_lt ht)) (Real.exp_pos _).le

noncomputable def complexExpIndicatorDef (G : ℝ → ℝ) (σ : ℝ) (t : ℝ) : ℂ :=
  Set.indicator (Set.Ioi 0) (fun t : ℝ => (G t : ℂ) * Complex.exp (-(σ : ℂ) * t)) t

theorem integrable_lem_104 (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (complexExpIndicatorDef G σ) := by
  unfold complexExpIndicatorDef
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact integrable_complex_lem_16 hG (s := (σ : ℂ)) (by simpa using hσ)

theorem integral_complex_lem_24 (hG : LipschitzOnWith L G (Set.Ici 0))
    (h_step_51591 : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ∫ u : ℝ, complexExpIndicatorDef G σ (T - u) * complexDef_205 u =
      ∫ ξ : ℝ, complexDef_499 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I) := by
  have hg := integrable_lem_104 hG hσ
  simp_rw [integral_complex_eq_lem_14, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1
    funext ξ
    have h1 : (fun u : ℝ => complexExpIndicatorDef G σ (T - u) *
        (Complex.exp (2 * π * (u * ξ) * Complex.I) * complexDef_499 ξ)) =
        fun u => (fun t : ℝ => complexExpIndicatorDef G σ t *
          (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complexDef_499 ξ)) (T - u) := by
      funext u
      simp
    rw [h1]
    refine (integral_sub_left_eq_self (fun t : ℝ => complexExpIndicatorDef G σ t *
      (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complexDef_499 ξ)) volume T).trans ?_
    have h2 : ∀ t : ℝ, complexExpIndicatorDef G σ t *
        (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complexDef_499 ξ) =
        Set.indicator (Set.Ioi 0) (fun t : ℝ =>
          (complexDef_499 ξ * Complex.exp (2 * π * (T * ξ) * Complex.I)) *
            ((G t : ℂ) * Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t))) t := by
      intro t
      simp only [complexExpIndicatorDef, Set.indicator]
      split_ifs
      · have he : Complex.exp (-(σ : ℂ) * t) * Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) =
            Complex.exp (2 * π * (T * ξ) * Complex.I) *
              Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        linear_combination ((G t : ℂ) * complexDef_499 ξ) * he
      · simp
    simp_rw [h2]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, ← h_step_51591 _ (by simp [hσ])]
  · have hb : Integrable (fun z : ℝ × ℝ => ‖complexExpIndicatorDef G σ (T - z.1)‖ * ‖complexDef_499 z.2‖)
        (volume.prod volume) :=
      (hg.comp_sub_left T).norm.mul_prod complexDef_232.integrable.norm
    refine hb.mono' ?_ ?_
    · have hc : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (2 * π * ((z.1 : ℂ) * z.2) * Complex.I) * complexDef_499 z.2) :=
        (Complex.continuous_exp.comp ((continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)).mul
          (continuous_lem_116.comp continuous_snd)
      exact (hg.comp_sub_left T).aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, norm_mul, Complex.norm_exp]
      simp

end aux_sym_9833
