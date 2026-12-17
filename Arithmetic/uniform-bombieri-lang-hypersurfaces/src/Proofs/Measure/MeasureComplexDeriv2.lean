import Proofs.Measure.MeasurableMeasureIntegral22

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureComplexNs

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasurableMeasureNs36
  aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureMatrixNs11

variable {n : ℕ}

def aux_sym_8490 (y : AuxStruct22 n) : ℝ := Real.smoothTransition (16 / 3 * (1 / 4 - aux_sym_1914 y))

theorem aux_lem_1607 : ContDiff ℝ ∞ (aux_sym_8490 : AuxStruct22 n → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub aux_lem_2878))

theorem aux_eq_lem_4839 {y : AuxStruct22 n} (hy : aux_sym_1914 y < 1 / 16) : aux_sym_8490 y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem aux_eq_zero_lem_1953 {y : AuxStruct22 n} (hy : 1 / 4 ≤ aux_sym_1914 y) : aux_sym_8490 y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem aux_lem_30841 (y : AuxStruct22 n) : 0 ≤ aux_sym_8490 y ∧ aux_sym_8490 y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem deriv_eq_zero_lem {y : AuxStruct22 n} (hy : aux_sym_1914 y < 1 / 16) : fderiv ℝ aux_sym_8490 y = 0 := by
  have h : (aux_sym_8490 : AuxStruct22 n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have ho : IsOpen {z : AuxStruct22 n | aux_sym_1914 z < 1 / 16} :=
      isOpen_lt (aux_lem_2878 (n := n)).continuous continuous_const
    filter_upwards [ho.mem_nhds hy] with z hz using aux_eq_lem_4839 hz
  rw [h.fderiv_eq, fderiv_const_apply]

theorem deriv_norm_le_lem_2 : ∃ K, 0 ≤ K ∧ ∀ y : AuxStruct22 n, ‖fderiv ℝ aux_sym_8490 y‖ ≤ K := by
  have hsupp : HasCompactSupport (aux_sym_8490 : AuxStruct22 n → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : AuxStruct22 n) 1) fun y hy => aux_eq_zero_lem_1953 ?_
    have h1 : 1 < ‖y‖ := by simpa using hy
    nlinarith [norm_le_lem_319 y]
  obtain ⟨K, hK⟩ := (aux_lem_1607.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

def aux_sym_5549 (P : AuxStruct22 n → ℂ) (y : AuxStruct22 n) : ℂ := (aux_sym_8490 y : ℂ) * cexp (1 / 2 * P y)

theorem nhds_of_complex_lem_3 (P : AuxStruct22 n → ℂ) {y : AuxStruct22 n} (hy : 1 / 4 < aux_sym_1914 y) :
    aux_sym_5549 P =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {z : AuxStruct22 n | 1 / 4 < aux_sym_1914 z} := isOpen_lt continuous_const (aux_lem_2878 (n := n)).continuous
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [aux_sym_5549, aux_eq_zero_lem_1953 hz.le]

theorem dist_mem_lem_2 {y : AuxStruct22 n} (hy : aux_sym_1914 y < 1) : y ∈ ball (0 : AuxStruct22 n) 1 := by
  rw [mem_ball_zero_iff]
  nlinarith [norm_le_lem_319 y, norm_nonneg y]

theorem of_complex_dist_lem_3 {P : AuxStruct22 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) : ContDiff ℝ ∞ (aux_sym_5549 P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : aux_sym_1914 y < 1
  · have h_step_33559 : ContDiffAt ℝ ∞ P y := hP.contDiffAt (isOpen_ball.mem_nhds (dist_mem_lem_2 hy))
    exact (ofRealCLM.contDiff.comp aux_lem_1607).contDiffAt.mul
      ((contDiffAt_const.mul h_step_33559).cexp)
  · exact contDiffAt_const.congr_of_eventuallyEq (nhds_of_complex_lem_3 P (by linarith))

theorem norm_le_lem_234 (j : Fin n) : ‖aux_decl_1015 j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [aux_decl_1015]
  · simp [aux_decl_1015, h]

theorem norm_exp_eq_of_complex_lem_9 (z : ℂ) : ‖cexp (1 / 2 * z)‖ ^ 2 = Real.exp z.re := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

theorem deriv_norm_le_of_complex_lem_6 {P : AuxStruct22 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) {y : AuxStruct22 n}
    (hy : y ∈ ball (0 : AuxStruct22 n) 1) (u : AuxStruct22 n) :
    ‖aux_sym_1609 (aux_sym_5549 P) y u‖ ≤ ‖cexp (1 / 2 * P y)‖ * (‖aux_sym_1609 P y u‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖ * ‖u‖) := by
  have h_step_28935 : HasFDerivAt P (fderiv ℝ P y) y :=
    ((hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hχ : HasFDerivAt (fun z => (aux_sym_8490 z : ℂ)) (ofRealCLM.comp (fderiv ℝ aux_sym_8490 y)) y :=
    ofRealCLM.hasFDerivAt.comp y ((aux_lem_1607.differentiable (by simp)) y).hasFDerivAt
  have hE := (h_step_28935.const_mul (1 / 2 : ℂ)).cexp
  have hg : HasFDerivAt (fun z => (aux_sym_8490 z : ℂ) * cexp (1 / 2 * P z)) _ y := hχ.mul hE
  set D := fderiv ℝ aux_sym_8490 y
  have key : aux_sym_1609 (aux_sym_5549 P) y u = cexp (1 / 2 * P y) * ((aux_sym_8490 y : ℂ) / 2 * aux_sym_1609 P y u +
      (((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2) := by
    unfold aux_sym_1609
    rw [show aux_sym_5549 P = fun z => (aux_sym_8490 z : ℂ) * cexp (1 / 2 * P z) from rfl, hg.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul]
    ring
  rw [key, norm_mul]
  gcongr
  have h1 : ‖(aux_sym_8490 y : ℂ) / 2 * aux_sym_1609 P y u‖ ≤ ‖aux_sym_1609 P y u‖ / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aux_lem_30841 y).1]
    have := (aux_lem_30841 y).2
    have := norm_nonneg (aux_sym_1609 P y u)
    simp only [RCLike.norm_ofNat]
    nlinarith
  have ha : ‖((D u : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]; exact D.le_opNorm u
  have hb : ‖((D (I • u) : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]
    calc ‖D (I • u)‖ ≤ ‖D‖ * ‖I • u‖ := D.le_opNorm _
      _ = ‖D‖ * ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖(((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2‖ ≤ ‖D‖ * ‖u‖ := by
    rw [norm_div]
    simp only [RCLike.norm_ofNat]
    have := norm_add_le ((D u : ℝ) : ℂ) (I * ((D (I • u) : ℝ) : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem norm_exp_eq_zero_of_complex_lem {P : AuxStruct22 n → ℂ} {v : AuxStruct22 n → ℝ} {c K : ℝ} (hP : ContDiffOn ℝ ∞ P (ball 0 1))
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (aux_sym_8490 : AuxStruct22 n → ℝ) y‖ ≤ K)
    (h_step_22719 : ∀ y ∈ ball (0 : AuxStruct22 n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧ ∀ u, ‖aux_sym_1609 P y u‖ ≤ c * ‖y‖ * ‖u‖) :
    (∀ y j, ‖aux_sym_1609 (aux_sym_5549 P) y (aux_decl_1015 j)‖ ^ 2 * Real.exp (-v y) ≤ auxDef_1848 (Real.exp c * (c / 2 + K) ^ 2) y) ∧
    (∀ y, ‖aux_sym_5549 P y‖ ^ 2 * Real.exp (-v y) ≤ Real.exp c) ∧ (∀ y, 1 / 4 ≤ aux_sym_1914 y → aux_sym_5549 P y = 0) ∧
    ‖aux_sym_5549 P 0‖ ^ 2 * Real.exp (-v 0) = 1 := by
  have hE : ∀ y ∈ ball (0 : AuxStruct22 n) 1, ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) ≤ Real.exp (c * ‖y‖ ^ 2) := by
    intro y hy
    rw [norm_exp_eq_of_complex_lem_9, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h_step_22719 y hy).1).2])
  have hy1 : ∀ y ∈ ball (0 : AuxStruct22 n) 1, ‖y‖ ^ 2 ≤ 1 := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine ⟨fun y j => ?_, fun y => ?_, fun y hy => by simp [aux_sym_5549, aux_eq_zero_lem_1953 hy], ?_⟩
  · by_cases h1 : aux_sym_1914 y < 1
    · have hy := dist_mem_lem_2 h1
      have hd := deriv_norm_le_of_complex_lem_6 hP hy (aux_decl_1015 j)
      have hdP := (h_step_22719 y hy).2 (aux_decl_1015 j)
      have hax := norm_le_lem_234 j
      have hny := norm_nonneg y
      have h_step_17915 : ‖aux_sym_1609 P y (aux_decl_1015 j)‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖ * ‖aux_decl_1015 j‖ ≤ c * ‖y‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖ := by
        have := norm_nonneg (fderiv ℝ (aux_sym_8490 : AuxStruct22 n → ℝ) y)
        have : c * ‖y‖ * ‖aux_decl_1015 j‖ ≤ c * ‖y‖ := mul_le_of_le_one_right (by positivity) hax
        nlinarith [norm_nonneg (aux_decl_1015 j)]
      have hsq : ‖aux_sym_1609 (aux_sym_5549 P) y (aux_decl_1015 j)‖ ^ 2 ≤
          ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left h_step_17915 (norm_nonneg _))) 2
      have aux_sym_4200 : Real.exp (c * ‖y‖ ^ 2) ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
      have h_step_7688 : ‖aux_sym_1609 (aux_sym_5549 P) y (aux_decl_1015 j)‖ ^ 2 * Real.exp (-v y) ≤
          Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖) ^ 2 := by
        calc ‖aux_sym_1609 (aux_sym_5549 P) y (aux_decl_1015 j)‖ ^ 2 * Real.exp (-v y)
            ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖) ^ 2 * Real.exp (-v y) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = (‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y)) * (c * ‖y‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖) ^ 2 := by ring
          _ ≤ Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hE y hy).trans aux_sym_4200) (sq_nonneg _)
      by_cases h2 : aux_sym_1914 y < 1 / 16
      · simp only [auxDef_1848, h2, ↓reduceIte]
        rw [deriv_eq_zero_lem h2, norm_zero, add_zero] at h_step_7688
        refine h_step_7688.trans ?_
        have hn := norm_le_lem_319 y
        have : (c * ‖y‖ / 2) ^ 2 ≤ (c / 2 + K) ^ 2 * aux_sym_1914 y := by
          have : (c * ‖y‖ / 2) ^ 2 = (c / 2) ^ 2 * ‖y‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn (by positivity) (by positivity)
        calc Real.exp c * (c * ‖y‖ / 2) ^ 2 ≤ Real.exp c * ((c / 2 + K) ^ 2 * aux_sym_1914 y) := by gcongr
          _ = Real.exp c * (c / 2 + K) ^ 2 * aux_sym_1914 y := by ring
      · simp only [auxDef_1848, h2, h1, ↓reduceIte]
        refine h_step_7688.trans ?_
        have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have : c * ‖y‖ / 2 + ‖fderiv ℝ aux_sym_8490 y‖ ≤ c / 2 + K := by
          have := hK y
          nlinarith
        gcongr
    · have h2 : ¬ aux_sym_1914 y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
      have hz : fderiv ℝ (aux_sym_5549 P) y = 0 := by
        rw [(nhds_of_complex_lem_3 P (by linarith : (1 : ℝ) / 4 < aux_sym_1914 y)).fderiv_eq, fderiv_const_apply]
      simp only [auxDef_1848, h1, h2, ↓reduceIte, aux_sym_1609, hz]
      simp
  · by_cases h1 : aux_sym_1914 y < 1
    · have hy := dist_mem_lem_2 h1
      have : ‖aux_sym_5549 P y‖ ^ 2 ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 := by
        rw [aux_sym_5549, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aux_lem_30841 y).1]
        have := (aux_lem_30841 y)
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      calc ‖aux_sym_5549 P y‖ ^ 2 * Real.exp (-v y) ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ Real.exp (c * ‖y‖ ^ 2) := hE y hy
        _ ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
    · rw [show aux_sym_5549 P y = 0 by simp [aux_sym_5549, aux_eq_zero_lem_1953 (by linarith : (1 : ℝ) / 4 ≤ aux_sym_1914 y)]]
      simp [Real.exp_nonneg]
  · have h0 : aux_sym_1914 (0 : AuxStruct22 n) = 0 := by simp [aux_sym_1914]
    have hc0 := aux_eq_lem_4839 (n := n) (y :=           0) (by rw [h0]; norm_num)
    have aux_sym_8919 : (P 0).re = v 0 := by
      have := (h_step_22719 0 (mem_ball_self one_pos)).1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith [abs_nonneg ((P 0).re - v 0),     abs_le.1 this]
    rw [aux_sym_5549, hc0, Complex.ofReal_one, one_mul, norm_exp_eq_of_complex_lem_9, aux_sym_8919, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureComplexNs
