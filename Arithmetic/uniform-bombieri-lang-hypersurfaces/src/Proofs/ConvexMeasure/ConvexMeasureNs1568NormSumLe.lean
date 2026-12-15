import Proofs.ConvexMeasure.ConvexMeasureNs318Submodule274

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs1568

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs656

variable {n : ℕ}

theorem norm_sum_le_lem_158 (y : Space2 n) : matrixNormSumDef y ≤ n * ‖y‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin n, ‖y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
    _ = n * ‖y‖ ^ 2 := by simp

theorem finrank_integral_le_lem : Module.finrank ℝ (Space2 n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem cont_sqrt_abs_ne_zero_lem {t : ℝ} (ht : 0 ≤ t) : t ^ ((n : ℝ) + 1 / 2) = t ^ n * Real.sqrt t := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by positivity), Real.sqrt_zero, mul_zero]
  · rw [Real.rpow_add h, Real.rpow_natCast, Real.sqrt_eq_rpow]

theorem convex_measure_prop_of_diff_on_diff_lem_10 (hH : ConvexMeasureNs814) (hn : 0 < n) {R l : ℝ} (hR : 1 < R) (hl : 0 ≤ l) {v : Space2 n → ℝ}
    (core_arithmetic_eq_lem_15176 : ContinuousAt v 0) {g : Space2 n → ℂ} (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) {M : ENNReal}
    (hM : M ≠ ⊤)
    (hex : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ h : Space2 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      mass_2 (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * matrixNormSumDef y + ((n : ℝ) + 1 / 2) * Real.log (matrixNormSumDef y + ε ^ 2)) ≤ M) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ h : Space2 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      mass_2 (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * matrixNormSumDef y + ((n : ℝ) + 1 / 2) * Real.log (matrixNormSumDef y + ε ^ 2)) ≤ M ∧
      ‖g 0‖ ≤ 2 * ‖h 0‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set a := g 0
  set δ := ‖a‖ / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ₁, h_le_hyp_12318, h_step_hyp_36242⟩ := Metric.continuousAt_iff.1 hg (δ / 2) (by positivity)
  obtain ⟨ρ₂, h_le_hyp_13762, h_eq_hyp_736⟩ := Metric.continuousAt_iff.1 core_arithmetic_eq_lem_15176 1 one_pos
  set V := volume.real (ball (0 : Space2 n) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set T := M.toReal
  set k : ℝ := (n : ℝ) + 1 / 2
  set Q := 2 * Real.exp (v 0 + 1) * ((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1) * (T + 1)
  have hQ : 0 < Q := by positivity
  set ε := min (min 1 (min ρ₁ ρ₂)) (δ ^ 2 * V / (2 * Q))
  have hε0 : 0 < ε := by positivity
  have prop_fld_734 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_le_hyp_14816 : ε ≤ ρ₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h_le_hyp_11410 : ε ≤ ρ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have matrix_linear_eq_zero_lem_110 : ε ≤ δ ^ 2 * V / (2 * Q) := min_le_right _ _
  obtain ⟨h, hh, h_sum_hyp_258⟩ := hex ε ⟨hε0, prop_fld_734⟩
  refine ⟨ε, ⟨hε0, prop_fld_734⟩, h, hh, h_sum_hyp_258, ?_⟩
  set w : Space2 n → ℝ := fun y => v y - l / 4 * matrixNormSumDef y + k * Real.log (matrixNormSumDef y + ε ^ 2)
  set B := Real.exp (v 0 + 1) * (((n : ℝ) + 1) * ε ^ 2) ^ k
  have hB : 0 ≤ B := by positivity
  have matrix_linear_exists_lem_288 : ∀ z ∈ ball (0 : Space2 n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2) ≤
      ENNReal.ofReal (2 * B) * ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z)) +
        ENNReal.ofReal (δ ^ 2 / 2) := by
    intro z hz
    have hz' : ‖z‖ < ε := mem_ball_zero_iff.1 hz
    have h_ne_zero_hyp_186 : ‖g z - a‖ < δ / 2 := by
      have := h_step_hyp_36242 (show dist z 0 < ρ₁ by rw [dist_zero_right]; linarith)
      rwa [dist_eq_norm] at this
    have h_step_hyp_30824 : v z ≤ v 0 + 1 := by
      have := h_eq_hyp_736 (show dist z 0 < ρ₂ by rw [dist_zero_right]; linarith)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]
    have hN := polynomial_rings_le_lem_1180 z
    have h_step_hyp_62912 : matrixNormSumDef z + ε ^ 2 ≤ ((n : ℝ) + 1) * ε ^ 2 := by
      have h1 := norm_sum_le_lem_158 z
      have h2 : ‖z‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz'.le 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
    have hpos : 0 < matrixNormSumDef z + ε ^ 2 := by positivity
    have h_step_hyp_55148 : Real.exp (w z) ≤ B := by
      have : Real.exp (w z) = Real.exp (v z) * Real.exp (-(l / 4 * matrixNormSumDef z)) * (matrixNormSumDef z + ε ^ 2) ^ k := by
        simp only [w]
        rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [this]
      have h1 : Real.exp (-(l / 4 * matrixNormSumDef z)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : (matrixNormSumDef z + ε ^ 2) ^ k ≤ (((n : ℝ) + 1) * ε ^ 2) ^ k :=
        Real.rpow_le_rpow hpos.le h_step_hyp_62912 (by positivity)
      calc Real.exp (v z) * Real.exp (-(l / 4 * matrixNormSumDef z)) * (matrixNormSumDef z + ε ^ 2) ^ k
          ≤ Real.exp (v 0 + 1) * 1 * (((n : ℝ) + 1) * ε ^ 2) ^ k := by
            gcongr
      _ = B := by ring
    have hsq : ‖h z - a‖ ^ 2 ≤ 2 * ‖g z - h z‖ ^ 2 + 2 * ‖g z - a‖ ^ 2 := by
      have : ‖h z - a‖ ≤ ‖g z - h z‖ + ‖g z - a‖ := by
        calc ‖h z - a‖ = ‖(g z - a) - (g z - h z)‖ := by congr 1; ring
          _ ≤ ‖g z - a‖ + ‖g z - h z‖ := norm_sub_le _ _
          _ = ‖g z - h z‖ + ‖g z - a‖ := add_comm _ _
      calc ‖h z - a‖ ^ 2 ≤ (‖g z - h z‖ + ‖g z - a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ ≤ 2 * ‖g z - h z‖ ^ 2 + 2 * ‖g z - a‖ ^ 2 := by nlinarith [sq_nonneg (‖g z - h z‖ - ‖g z - a‖)]
    have hgh : ‖g z - h z‖ ^ 2 ≤ B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) := by
      have e : ‖g z - h z‖ ^ 2 = Real.exp (w z) * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [e]
      refine mul_le_mul_of_nonneg_right h_step_hyp_55148 (by positivity) |>.trans (le_of_eq ?_)
      rw [← e]
    have hfin : ‖h z - a‖ ^ 2 ≤ 2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + δ ^ 2 / 2 := by
      nlinarith [norm_nonneg (g z - a)]
    calc ENNReal.ofReal (‖h z - a‖ ^ 2) ≤ ENNReal.ofReal (2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + δ ^ 2 / 2) :=
          ENNReal.ofReal_le_ofReal hfin
      _ ≤ ENNReal.ofReal (2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z))) + ENNReal.ofReal (δ ^ 2 / 2) :=
          ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
  have h_cont_hyp_126 := ((hH n (ball 0 R) isOpen_ball).1 (fun z => h z - a) (hh.sub_const a)).2 0 ε hε0
    (ball_subset_ball (by linarith))
  have hint : ∫⁻ z in ball (0 : Space2 n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2) ≤
      ENNReal.ofReal (2 * B) * M + ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : Space2 n) ε) := by
    calc ∫⁻ z in ball (0 : Space2 n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2)
        ≤ ∫⁻ z in ball (0 : Space2 n) ε, (ENNReal.ofReal (2 * B) *
            ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + ENNReal.ofReal (δ ^ 2 / 2)) :=
          setLIntegral_mono' measurableSet_ball matrix_linear_exists_lem_288
      _ = ENNReal.ofReal (2 * B) * (∫⁻ z in ball (0 : Space2 n) ε,
            ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z))) +
            ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : Space2 n) ε) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (2 * B) * M + ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : Space2 n) ε) := by
          gcongr
          exact (lintegral_mono_set (ball_subset_ball (by linarith))).trans h_sum_hyp_258
  have h_step_hyp_44352 : volume (ball (0 : Space2 n) ε) = ENNReal.ofReal (ε ^ (2 * n) * V) := by
    rw [Measure.addHaar_ball _ _ hε0.le, finrank_integral_le_lem, ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [V, Measure.real]
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hM' : M = ENNReal.ofReal T := (ENNReal.ofReal_toReal hM).symm
  have h_eq_hyp_5114 := h_cont_hyp_126.trans hint
  rw [h_step_hyp_44352, hM', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_eq_hyp_5114
  have h_step_hyp_39752 : B = Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * (ε ^ (2 * n) * ε) := by
    simp only [B]
    rw [cont_sqrt_abs_ne_zero_lem (by positivity), mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq hε0.le, ← pow_mul]
    ring
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have h_step_hyp_17672 : 0 < ε ^ (2 * n) * V := by positivity
  have h_eq_hyp_322 : 2 * B * T ≤ δ ^ 2 / 2 * (ε ^ (2 * n) * V) := by
    rw [h_step_hyp_39752]
    have h_step_hyp_13076 : ε * (2 * Q) ≤ δ ^ 2 * V := by
      rw [le_div_iff₀ (by positivity)] at matrix_linear_eq_zero_lem_110
      linarith
    have : 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * T ≤ δ ^ 2 / 2 * V := by
      have val_fld_5822 : T ≤ T + 1 := by linarith
      have hP : 0 ≤ Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε := by positivity
      calc 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * T
          ≤ 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * (T + 1) := by gcongr
        _ = ε * (2 * Q) / 2 := by simp only [Q]; ring
        _ ≤ δ ^ 2 * V / 2 := by linarith
        _ = δ ^ 2 / 2 * V := by ring
    have hε2 : 0 ≤ ε ^ (2 * n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hε2]
  have h_ne_zero_hyp_280 : ‖h 0 - a‖ ^ 2 ≤ δ ^ 2 := by
    have h1 : ‖h 0 - a‖ ^ 2 * (ε ^ (2 * n) * V) ≤ δ ^ 2 * (ε ^ (2 * n) * V) := by nlinarith
    exact le_of_mul_le_mul_right h1 h_step_hyp_17672
  have h_norm_le_hyp_130 : ‖h 0 - a‖ ≤ δ := by
    nlinarith [norm_nonneg (h 0 - a)]
  have : ‖a‖ ≤ ‖h 0‖ + ‖h 0 - a‖ := by
    calc ‖a‖ = ‖h 0 - (h 0 - a)‖ := by congr 1; ring
      _ ≤ ‖h 0‖ + ‖h 0 - a‖ := norm_sub_le _ _
  simp only [δ] at h_norm_le_hyp_130
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs1568
