module

public import Proofs.Complex.ComplexCardSum
public import Proofs.Measure.MeasureComplexDerivLe12
public import Proofs.Measure.MeasureIntegralComplexEq12
public import Proofs.Measure.MeasureIntegrableIntegralEq55
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace aux_sym_10207.AuxNs3429

open Complex MeasureTheory
open Filter Topology

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def complexCardSumDef_2 (D : AuxNs208 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexDef_342 ξ h s +
    dslope (fun z => complexDef_342 ξ h z - complexDef_342 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)

theorem log_le_lem_423 (y : ℝ) : Real.log (2 + |y|) ≤ 4 * √(1 + |y|) := by
  have hy0 := abs_nonneg y
  have e : (2 : ℝ) + |y| = 1 + (1 + |y|) := by ring
  rw [e]
  have h1 := Real.log_sqrt (show (0 : ℝ) ≤ 1 + (1 + |y|) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (1 + |y|) by positivity))
  have h3 : √(1 + (1 + |y|)) ≤ 2 * √(1 + |y|) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  linarith

theorem norm_le_of_complex_lem_149 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (h0 : 3 / 5 ≤ s.re)
    (h1 : s.re ≤ 2) :
    ‖complexDef_342 ξ h s‖ ≤ 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
  have hy0 := abs_nonneg s.im
  have h_step_34578 := hh.ne'
  have hsn : 3 / 10 * (1 + |s.im|) ≤ ‖s‖ := by
    have a1 := Complex.re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    linarith
  have h_step_55159 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at a1
    rw [Complex.add_im, Complex.one_im, add_zero] at a2
    linarith
  have hb := norm_le_of_complex_lem_46 hξ hh (s := s) (by linarith)
  have aux_sym_7333 : 0 ≤ (1 + ξ + h) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hP : (ξ + h) ^ (s.re + 1) ≤ (1 + ξ + h) ^ (3 : ℝ) :=
    le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have aux_sym_8200 : 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) ≤ ‖s‖ * ‖s + 1‖ :=
    mul_le_mul hsn h_step_55159 (by positivity) (norm_nonneg _)
  have hden : h * (3 / 20 * (1 + |s.im|) ^ 2) ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have e : 3 / 20 * (1 + |s.im|) ^ 2 = 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) := by ring
    rw [e]
    exact aux_sym_8200
  have h_step_31994 : 0 < h * (3 / 20 * (1 + |s.im|) ^ 2) := mul_pos hh (by positivity)
  calc ‖complexDef_342 ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := hb
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (norm_nonneg _))
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * (3 / 20 * (1 + |s.im|) ^ 2)) :=
        div_le_div_of_nonneg_left (by linarith) h_step_31994 hden
    _ = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
        field_simp <;> ring

theorem complex_deriv_lt_lem_2 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    DifferentiableOn ℂ (dslope (fun z => complexDef_342 ξ h z - complexDef_342 ξ h 1 * (2 / (z + 1))) 1)
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_dslope
    (hU.mem_nhds (by show (0 : ℝ) < (1 : ℂ).re; norm_num))).2 ?_
  intro z hz
  have hz' : 0 < z.re := hz
  have aux_sym_10234 : z + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (complexDef_342 ξ h) z := complex_deriv_lem_47 hξ hh hz'
  have h2 : DifferentiableAt ℂ (fun z : ℂ => complexDef_342 ξ h 1 * (2 / (z + 1))) z := by
    fun_prop (disch := exact aux_sym_10234)
  exact (h1.sub h2).differentiableWithinAt

theorem complex_norm_le_lem_12 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) : ∃ aux_sym_2821 : ℝ, 0 ≤ aux_sym_2821 ∧
    ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖dslope (fun z => complexDef_342 ξ h z - complexDef_342 ξ h 1 * (2 / (z + 1))) 1 s‖ ≤
        aux_sym_2821 / (1 + |s.im|) ^ 2 := by
  have hd := complex_deriv_lt_lem_2 hξ hh
  have h_step_55462 : (Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    show 0 < z.re
    linarith [hz.1.1]
  obtain ⟨aux_sym_2850, h_step_22929⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.mono h_step_55462)
  obtain ⟨AuxStruct224, h_step_12115⟩ : ∃ AuxStruct224 : ℝ, AuxStruct224 = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  have h_step_53154 : 0 ≤ AuxStruct224 := by
    rw [h_step_12115]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨t1, aux_sym_799⟩ : ∃ t1 : ℝ, t1 = ‖complexDef_342 ξ h 1‖ := ⟨_, rfl⟩
  have h_step_6817 : 0 ≤ t1 := by rw [aux_sym_799]; exact norm_nonneg _
  have h_step_3726 := abs_nonneg aux_sym_2850
  refine ⟨9 * |aux_sym_2850| + 3 / 2 * (AuxStruct224 + 4 * t1), by positivity, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases hy2 : |s.im| ≤ 2
  · have hmem : s ∈ Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h0, h1⟩, abs_le.1 hy2⟩
    have hb := h_step_22929 s hmem
    have h_step_42112 : (1 + |s.im|) ^ 2 ≤ 9 := by nlinarith
    have h_step_256 : |aux_sym_2850| ≤ 9 * |aux_sym_2850| / (1 + |s.im|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h_step_42112 h_step_3726]
    calc _ ≤ |aux_sym_2850| := hb.trans (le_abs_self _)
      _ ≤ 9 * |aux_sym_2850| / (1 + |s.im|) ^ 2 := h_step_256
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push_neg at hy2
    have hs1 : s ≠ 1 := by
      intro e
      rw [e, Complex.one_im, abs_zero] at hy2
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field]
    beta_reduce
    have hg1 : complexDef_342 ξ h 1 - complexDef_342 ξ h 1 * (2 / ((1 : ℂ) + 1)) = 0 := by norm_num
    rw [hg1, sub_zero, norm_div]
    have hn2 : ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / (1 + |s.im|) := by
      have h_step_55159 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
        have a1 := Complex.re_le_norm (s + 1)
        have a2 := Complex.abs_im_le_norm (s + 1)
        rw [Complex.add_re, Complex.one_re] at a1
        rw [Complex.add_im, Complex.one_im, add_zero] at a2
        linarith
      rw [norm_div]
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e2]
      calc 2 / ‖s + 1‖ ≤ 2 / ((1 + |s.im|) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h_step_55159
        _ = 4 / (1 + |s.im|) := by field_simp <;> ring
    have htm : ‖complexDef_342 ξ h s‖ ≤ AuxStruct224 / (1 + |s.im|) := by
      refine (norm_le_of_complex_lem_149 hξ hh h0 h1).trans ?_
      rw [← h_step_12115]
      exact div_le_div_of_nonneg_left h_step_53154 hu0 (le_self_pow₀ (by linarith) (by norm_num))
    have hgs : ‖complexDef_342 ξ h s - complexDef_342 ξ h 1 * (2 / (s + 1))‖ ≤ (AuxStruct224 + 4 * t1) / (1 + |s.im|) := by
      calc ‖complexDef_342 ξ h s - complexDef_342 ξ h 1 * (2 / (s + 1))‖
          ≤ ‖complexDef_342 ξ h s‖ + ‖complexDef_342 ξ h 1 * (2 / (s + 1))‖ := norm_sub_le _ _
        _ ≤ AuxStruct224 / (1 + |s.im|) + t1 * (4 / (1 + |s.im|)) := by
            rw [norm_mul, ← aux_sym_799]
            exact add_le_add htm (mul_le_mul_of_nonneg_left hn2 h_step_6817)
        _ = (AuxStruct224 + 4 * t1) / (1 + |s.im|) := by ring
    have aux_sym_4595 : 2 / 3 * (1 + |s.im|) ≤ ‖s - 1‖ := by
      have a2 := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at a2
      linarith
    have aux_sym_2439 : 0 ≤ (AuxStruct224 + 4 * t1) / (1 + |s.im|) := div_nonneg (by linarith) hu0.le
    calc ‖complexDef_342 ξ h s - complexDef_342 ξ h 1 * (2 / (s + 1))‖ / ‖s - 1‖
        ≤ ((AuxStruct224 + 4 * t1) / (1 + |s.im|)) / (2 / 3 * (1 + |s.im|)) :=
          (div_le_div_of_nonneg_right hgs (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left aux_sym_2439 (by positivity) aux_sym_4595)
      _ = 3 / 2 * (AuxStruct224 + 4 * t1) / (1 + |s.im|) ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem complex_deriv_lem_73 (D : AuxNs208 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (complexCardSumDef_2 D σ ξ h) z := by
  have h_step_18726 : 0 < z.re := by linarith
  have h_step_42921 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
    intro k
    have aux_sym_8036 : D.fn k z ≠ 0 := D.fld_1716 k z hz
    exact (((D.aux_sym_1562 k).analyticAt z).deriv.differentiableAt).div ((D.aux_sym_1562 k) z) aux_sym_8036
  have h_step_16013 : DifferentiableAt ℂ (complexDef_342 ξ h) z := complex_deriv_lem_47 hξ hh h_step_18726
  have h_step_24935 := (complex_deriv_lt_lem_2 hξ hh).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {z : ℂ | 0 < z.re} from h_step_18726))
  show DifferentiableAt ℂ (fun s => -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexDef_342 ξ h s +
    dslope (fun z => complexDef_342 ξ h z - complexDef_342 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)) z
  fun_prop

theorem complex_norm_le_lem_125 (D : AuxNs208 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖complexCardSumDef_2 D σ ξ h s‖ ≤ K * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨aux_sym_5538, -, aux_sym_7773⟩ := D.aux_lem_5742
  obtain ⟨aux_sym_2821, h_step_588, h_step_13652⟩ := complex_norm_le_lem_12 hξ hh
  obtain ⟨AuxStruct224, h_step_12115⟩ : ∃ AuxStruct224 : ℝ, AuxStruct224 = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  obtain ⟨aux_sym_2428, h_step_10688⟩ : ∃ aux_sym_2428 : ℝ, aux_sym_2428 = ∑ k, ‖D.coef σ k‖ := ⟨_, rfl⟩
  have h_step_45135 : 0 ≤ aux_sym_2428 := by rw [h_step_10688]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨aux_sym_2428 * 40 * |aux_sym_5538| * AuxStruct224 + aux_sym_2821, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  have h_step_46413 : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith)
  have aux_sym_5417 := log_le_lem_423 s.im
  have h_step_42921 : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |aux_sym_5538| * √(1 + |s.im|) := by
    intro k
    have hk := aux_sym_7773 k (1 / 10) s (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e : aux_sym_5538 * Real.log (2 + |s.im|) / (1 / 10) = 10 * (aux_sym_5538 * Real.log (2 + |s.im|)) := by ring
    rw [e] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self aux_sym_5538)) h_step_46413,
      mul_nonneg (abs_nonneg aux_sym_5538) (sub_nonneg.2 aux_sym_5417)]
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ aux_sym_2428 * (40 * |aux_sym_5538| * √(1 + |s.im|)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [h_step_10688, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h_step_42921 k) (norm_nonneg _)
  have htm : ‖complexDef_342 ξ h s‖ ≤ AuxStruct224 / (1 + |s.im|) ^ 2 := by
    rw [h_step_12115]
    exact norm_le_of_complex_lem_149 hξ hh h0 h1
  have h_step_27497 : ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexDef_342 ξ h s‖ ≤
      aux_sym_2428 * 40 * |aux_sym_5538| * AuxStruct224 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [norm_mul, norm_neg]
    calc _ ≤ aux_sym_2428 * (40 * |aux_sym_5538| * √(1 + |s.im|)) * (AuxStruct224 / (1 + |s.im|) ^ 2) :=
          mul_le_mul hsum htm (norm_nonneg _) (mul_nonneg h_step_45135 (by positivity))
      _ = _ := by ring
  have hcard : ‖dslope (fun z => complexDef_342 ξ h z - complexDef_342 ξ h 1 * (2 / (z + 1))) 1 s /
      (Fintype.card G : ℂ)‖ ≤ ‖dslope (fun z => complexDef_342 ξ h z - complexDef_342 ξ h 1 * (2 / (z + 1))) 1 s‖ := by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa using h1
  have h_step_50534 : 1 ≤ √(1 + |s.im|) := Real.one_le_sqrt.2 (by linarith)
  have h_step_43783 : √(1 + |s.im|) / (1 + |s.im|) ^ 2 = (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have h_step_51830 : aux_sym_2821 / (1 + |s.im|) ^ 2 ≤ aux_sym_2821 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right h_step_588 h_step_50534) (by positivity)
  calc ‖complexCardSumDef_2 D σ ξ h s‖
      ≤ ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexDef_342 ξ h s‖ +
          ‖dslope (fun z => complexDef_342 ξ h z - complexDef_342 ξ h 1 * (2 / (z + 1))) 1 s /
            (Fintype.card G : ℂ)‖ := norm_add_le _ _
    _ ≤ aux_sym_2428 * 40 * |aux_sym_5538| * AuxStruct224 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) + aux_sym_2821 / (1 + |s.im|) ^ 2 :=
        add_le_add h_step_27497 (hcard.trans (h_step_13652 s h0 h1))
    _ ≤ (aux_sym_2428 * 40 * |aux_sym_5538| * AuxStruct224 + aux_sym_2821) * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
        rw [add_mul]
        linarith
    _ = (aux_sym_2428 * 40 * |aux_sym_5538| * AuxStruct224 + aux_sym_2821) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by rw [h_step_43783]

theorem integrable_integral_eq_lem_9 (D : AuxNs208 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable (fun t : ℝ => complexCardSumDef_2 D σ ξ h (2 + t * I)) ∧
    Integrable (fun t : ℝ => complexCardSumDef_2 D σ ξ h (3 / 5 + t * I)) ∧
    ∫ t : ℝ, complexCardSumDef_2 D σ ξ h (2 + t * I) = ∫ t : ℝ, complexCardSumDef_2 D σ ξ h (3 / 5 + t * I) := by
  obtain ⟨K, hK⟩ := complex_norm_le_lem_125 D σ hξ hh
  have hf : ∀ z : ℂ, 3 / 5 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ (complexCardSumDef_2 D σ ξ h) z :=
    fun z h0 _ => complex_deriv_lem_73 D σ hξ hh (by linarith)
  have h_step_40152 : ∀ x y : ℝ, 3 / 5 ≤ x → x ≤ 2 →
      ‖complexCardSumDef_2 D σ ξ h (x + y * I)‖ ≤ K * (1 + |y|) ^ (-(3 / 2 : ℝ)) := by
    intro x y hx0 hx1
    have aux_sym_8919 : ((x : ℂ) + y * I).re = x := by simp
    have aux_sym_6739 : ((x : ℂ) + y * I).im = y := by simp
    have hb := hK ((x : ℂ) + y * I) (by rw [aux_sym_8919]; exact hx0) (by rw [aux_sym_8919]; exact hx1)
    rwa [aux_sym_6739] at hb
  have hcont : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Continuous fun t : ℝ => complexCardSumDef_2 D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    refine continuous_iff_continuousAt.2 fun t => ?_
    have aux_sym_8919 : ((x : ℂ) + t * I).re = x := by simp
    have hz := hf ((x : ℂ) + t * I) (by rw [aux_sym_8919]; exact hx0) (by rw [aux_sym_8919]; exact hx1)
    exact ContinuousAt.comp (g := complexCardSumDef_2 D σ ξ h) hz.continuousAt (by fun_prop)
  have hint : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Integrable fun t : ℝ => complexCardSumDef_2 D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
    refine Integrable.mono' (hI.const_mul K) (hcont x hx0 hx1).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact h_step_40152 x t hx0 hx1
  have hε : Tendsto (fun r : ℝ => K * (1 + r) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K
    simpa [Function.comp_def] using h1
  have key := AuxNs4591.integral_eq_of_integrable_complex_lem (f := complexCardSumDef_2 D σ ξ h) (x0 := 3 / 5) (x1 := 2) (by norm_num) hf
    (hint _ le_rfl (by norm_num)) (hint 2 (by norm_num) le_rfl) hε (fun x y h0 h1 => h_step_40152 x y h0 h1)
  have aux_sym_4725 := hint 2 (by norm_num) le_rfl
  have h_step_18156 := hint (3 / 5) le_rfl (by norm_num)
  push_cast at key aux_sym_4725 h_step_18156
  exact ⟨aux_sym_4725, h_step_18156, key.symm⟩

end aux_sym_10207.AuxNs3429
