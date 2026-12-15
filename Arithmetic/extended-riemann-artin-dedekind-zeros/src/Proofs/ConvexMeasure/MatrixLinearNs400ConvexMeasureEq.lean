module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374.MatrixLinearNs400

open MeasureTheory Complex

variable {G : Type*} [Group G] [Fintype G]

theorem convex_measure_eq_lem_7340 (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) {u : ℝ} (hu : 0 ≤ u)
    (h_step_hyp_4510 : u ≤ T) :
    target γ ψ u0 T τ u = u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) := by
  unfold target
  rw [if_pos ⟨hu, h_step_hyp_4510⟩]

theorem measurable_prop_lem_48 (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) :
    Measurable (target γ ψ u0 T τ) := by
  unfold target
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem core_arithmetic_mem_lem_24 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0) (T : ℝ)
    (τ : G) (u : ℝ) :
    0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0)) ∧
      target γ ψ u0 T τ u ≤ 2 := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  unfold target
  split_ifs with h
  · obtain ⟨h0, hT⟩ := h
    have hb : 0 < u0 / (u0 + u) := div_pos hu0 (by linarith)
    have hb1 : u0 / (u0 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := abs_le.mp (core_arithmetic_eq_of_has_deriv_lem_2 u)
    rw [max_eq_left h0]
    refine ⟨mul_nonneg hb.le (by linarith), by nlinarith, by nlinarith⟩
  · have h1 : 0 < u0 + max u 0 := by have := le_max_right u 0; linarith
    exact ⟨le_rfl, by positivity, by norm_num⟩

theorem integrable_prop_of_norm_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ}
    (hu0 : 0 < u0) (T : ℝ) (τ : G) (a b : ℝ) :
    IntervalIntegrable (target γ ψ u0 T τ) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    (measurable_prop_lem_48 γ ψ u0 T τ).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨h0, -, h2⟩ := core_arithmetic_mem_lem_24 hψ hu0 T τ u
  show ‖target γ ψ u0 T τ u‖ ≤ 2
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h2

theorem abs_le_of_norm_lem_8 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T a u v : ℝ}
    (hu0 : 1 ≤ u0) (ha : 0 ≤ a) (hau : a ≤ u) (h_step_hyp_4510 : u ≤ T) (hav : a ≤ v) (h_step_hyp_43026 : v ≤ T)
    (τ : G) :
    |target γ ψ u0 T τ u - target γ ψ u0 T τ v| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |u - v| := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  have h_ne_zero_hyp_1544 : 0 < u0 := by linarith
  have hu : 0 ≤ u := ha.trans hau
  have core_arithmetic_eq_lem_15176 : 0 ≤ v := ha.trans hav
  rw [convex_measure_eq_lem_7340 γ ψ u0 T τ hu h_step_hyp_4510, convex_measure_eq_lem_7340 γ ψ u0 T τ core_arithmetic_eq_lem_15176 h_step_hyp_43026]
  set bu := u0 / (u0 + u) with hbu
  set bv := u0 / (u0 + v) with hbv
  set poly_prop_of_coeff_lem_4 := u0 / (u0 + a) with hba
  set det_eq_lem_344 := (ψ τ * cexp (γ * u * I)).re with hgu
  set matrixLinearDef_1624 := (ψ τ * cexp (γ * v * I)).re with h_step_hyp_15664
  have h_eq_hyp_5748 := abs_le.mp (core_arithmetic_eq_of_has_deriv_lem_2 u)
  have h_ne_zero_hyp_1482 : 0 ≤ poly_prop_of_coeff_lem_4 := div_nonneg h_ne_zero_hyp_1544.le (by linarith)
  have h_le_hyp_10312 : 0 ≤ bv := div_nonneg h_ne_zero_hyp_1544.le (by linarith)
  have h_abs_le_hyp_210 : |bu - bv| ≤ poly_prop_of_coeff_lem_4 * |u - v| := by
    have hp : 0 < (u0 + u) * (u0 + v) := mul_pos (by linarith) (by linarith)
    have e : bu - bv = u0 * (v - u) / ((u0 + u) * (u0 + v)) := by
      rw [hbu, hbv]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos h_ne_zero_hyp_1544, abs_of_pos hp, abs_sub_comm v u,
      div_le_iff₀ hp]
    have key : u0 ≤ poly_prop_of_coeff_lem_4 * ((u0 + u) * (u0 + v)) := by
      rw [hba, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h1 : u0 + a ≤ u0 + u := by linarith
      have h2 : 1 ≤ u0 + v := by linarith
      have h3 : (u0 + a) * 1 ≤ (u0 + u) * (u0 + v) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)
      nlinarith
    have hab := abs_nonneg (u - v)
    nlinarith
  have hguv : |det_eq_lem_344 - matrixLinearDef_1624| ≤ |γ| * |u - v| := by
    have e : det_eq_lem_344 - matrixLinearDef_1624 = (ψ τ * (cexp (γ * u * I) - cexp (γ * v * I))).re := by
      rw [hgu, h_step_hyp_15664, mul_sub, Complex.sub_re]
    rw [e]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have matrix_linear_eq_lem_5150 : ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ |γ| * |u - v| := by
      have e2 : cexp (γ * u * I) - cexp (γ * v * I) =
          cexp (γ * v * I) * (cexp (I * ((γ * (u - v) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      rw [e2, norm_mul, show (γ : ℂ) * v * I = ((γ * v : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
    calc ‖ψ τ‖ * ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ 1 * (|γ| * |u - v|) :=
          mul_le_mul (hψ τ) matrix_linear_eq_lem_5150 (norm_nonneg _) zero_le_one
      _ = |γ| * |u - v| := one_mul _
  have h_le_hyp_1708 : bv ≤ poly_prop_of_coeff_lem_4 := div_le_div_of_nonneg_left h_ne_zero_hyp_1544.le (by linarith) (by linarith)
  have h1 : |1 + det_eq_lem_344| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : bu * (1 + det_eq_lem_344) - bv * (1 + matrixLinearDef_1624) = (bu - bv) * (1 + det_eq_lem_344) + bv * (det_eq_lem_344 - matrixLinearDef_1624) := by ring
  rw [e]
  calc |(bu - bv) * (1 + det_eq_lem_344) + bv * (det_eq_lem_344 - matrixLinearDef_1624)| ≤ |bu - bv| * |1 + det_eq_lem_344| + bv * |det_eq_lem_344 - matrixLinearDef_1624| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h_le_hyp_10312]
    _ ≤ (poly_prop_of_coeff_lem_4 * |u - v|) * 2 + poly_prop_of_coeff_lem_4 * (|γ| * |u - v|) :=
        add_le_add (mul_le_mul h_abs_le_hyp_210 h1 (abs_nonneg _) (by positivity))
          (mul_le_mul h_le_hyp_1708 hguv (abs_nonneg _) h_ne_zero_hyp_1482)
    _ = (2 + |γ|) * poly_prop_of_coeff_lem_4 * |u - v| := by ring

theorem measurable_prop_lem_26 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) :
    Measurable (IsSumIntegralLePred2 γ ψ u0 T Δ R τ) := by
  unfold IsSumIntegralLePred2
  exact Finset.measurable_sum _ fun r _ =>
    Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem integral_eq_lem_310 (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) {Δ : ℝ} (h_le_hyp_10234 : 0 < Δ) {R r : ℕ}
    (hr : r < R) (τ : G) {u : ℝ} (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < ((r : ℝ) + 1) * Δ) :
    IsSumIntegralLePred2 γ ψ u0 T Δ R τ u =
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ := by
  unfold IsSumIntegralLePred2
  rw [Finset.sum_eq_single r]
  · rw [if_pos ⟨hu1, hu2⟩]
  · intro r' _ coeff_ne_zero_of_val_lem
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply coeff_ne_zero_of_val_lem
    have a1 : (r' : ℝ) < r + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_le_hyp_10234.le
      linarith
    have a2 : (r : ℝ) < r' + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_le_hyp_10234.le
      linarith
    have mvpoly_poly_eq_lem_1986 : r' < r + 1 := by exact_mod_cast a1
    have polynomial_rings_eq_lem_4406 : r < r' + 1 := by exact_mod_cast a2
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h

theorem convex_measure_eq_zero_lem_74 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) {u : ℝ}
    (hu : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ)) :
    IsSumIntegralLePred2 γ ψ u0 T Δ R τ u = 0 := by
  unfold IsSumIntegralLePred2
  exact Finset.sum_eq_zero fun r hr => if_neg (hu r (Finset.mem_range.mp hr))

theorem integral_le_of_norm_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_le_hyp_10234 : 0 < Δ) (r : ℕ) (τ : G) :
    0 ≤ (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ∧
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ≤ 2 := by
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hI := integrable_prop_of_norm_lem (γ := γ) hψ hu0 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have h0 : 0 ≤ ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v :=
    intervalIntegral.integral_nonneg hle fun v _ => (core_arithmetic_mem_lem_24 hψ hu0 T τ v).1
  have h2 : (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) ≤
      ∫ _ in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hle hI intervalIntegrable_const
      fun v _ => (core_arithmetic_mem_lem_24 hψ hu0 T τ v).2.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  refine ⟨div_nonneg h0 h_le_hyp_10234.le, (div_le_iff₀ h_le_hyp_10234).mpr ?_⟩
  nlinarith

theorem convex_measure_le_of_norm_lem_2 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_le_hyp_10234 : 0 < Δ) (R : ℕ) (τ : G) (u : ℝ) :
    0 ≤ IsSumIntegralLePred2 γ ψ u0 T Δ R τ u ∧ IsSumIntegralLePred2 γ ψ u0 T Δ R τ u ≤ 2 := by
  by_cases h : ∃ r < R, (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ
  · obtain ⟨r, hr, h1, h2⟩ := h
    rw [integral_eq_lem_310 γ ψ u0 T h_le_hyp_10234 hr τ h1 h2]
    exact integral_le_of_norm_lem hψ hu0 T h_le_hyp_10234 r τ
  · have h' : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ) :=
      fun r hr hh => h ⟨r, hr, hh⟩
    rw [convex_measure_eq_zero_lem_74 γ ψ u0 T Δ R τ h']
    norm_num

theorem abs_integral_le_of_norm_lem_2 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} (hu0 : 1 ≤ u0)
    (h_le_hyp_10234 : 0 < Δ) {r : ℕ} (h_mem_hyp_1330 : ((r : ℝ) + 1) * Δ ≤ T) (τ : G) {u : ℝ}
    (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u ≤ ((r : ℝ) + 1) * Δ) :
    |(∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ - target γ ψ u0 T τ u| ≤
      (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
  have h_ne_zero_hyp_1544 : 0 < u0 := by linarith
  have hr0 : 0 ≤ (r : ℝ) * Δ := by positivity
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have polynomial_rings_eq_lem_496 : 0 ≤ u0 / (u0 + r * Δ) := div_nonneg h_ne_zero_hyp_1544.le (by linarith)
  set C := (2 + |γ|) * (u0 / (u0 + r * Δ)) * Δ with hC
  set MatrixLinearNs2386 := ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v with h_eq_hyp_6924
  have hI := integrable_prop_of_norm_lem (γ := γ) hψ h_ne_zero_hyp_1544 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have hbound : ∀ v ∈ Set.uIoc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ),
      ‖target γ ψ u0 T τ v - target γ ψ u0 T τ u‖ ≤ C := by
    intro v core_arithmetic_eq_lem_15176
    rw [Set.uIoc_of_le hle] at core_arithmetic_eq_lem_15176
    rw [Real.norm_eq_abs]
    refine (abs_le_of_norm_lem_8 hψ hu0 hr0 core_arithmetic_eq_lem_15176.1.le (core_arithmetic_eq_lem_15176.2.trans h_mem_hyp_1330) hu1 (hu2.trans h_mem_hyp_1330) τ).trans ?_
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) polynomial_rings_eq_lem_496)
    rw [abs_le]
    constructor <;> nlinarith [core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => target γ ψ u0 T τ v - target γ ψ u0 T τ u) hbound
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hn
  have h_step_hyp_5512 : ((r : ℝ) + 1) * Δ - r * Δ = Δ := by ring
  rw [h_step_hyp_5512, Real.norm_eq_abs, abs_of_pos h_le_hyp_10234] at hn
  have e : MatrixLinearNs2386 / Δ - target γ ψ u0 T τ u = (MatrixLinearNs2386 - Δ * target γ ψ u0 T τ u) / Δ := by
    field_simp
  rw [e, abs_div, abs_of_pos h_le_hyp_10234, div_le_iff₀ h_le_hyp_10234]
  calc |MatrixLinearNs2386 - Δ * target γ ψ u0 T τ u| ≤ C * Δ := hn
    _ = (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) * Δ := by rw [hC]; ring

end ArtinDedekindLSeries.ConvexMeasureNs374.MatrixLinearNs400
