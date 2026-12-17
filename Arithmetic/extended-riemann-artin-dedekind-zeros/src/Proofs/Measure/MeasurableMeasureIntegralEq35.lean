module

public import Proofs.Measure.MeasureIntegralComplex21
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace aux_sym_10207.AuxNs1330.AuxNs1136

open MeasureTheory Complex

variable {G : Type*} [Group G] [Fintype G]

theorem eq_of_complex_lem_1065 (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) {u : ℝ} (hu : 0 ≤ u)
    (h_step_3958 : u ≤ T) :
    target γ ψ u0 T τ u = u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) := by
  unfold target
  rw [if_pos ⟨hu, h_step_3958⟩]

theorem measurable_of_complex_lem_4 (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) :
    Measurable (target γ ψ u0 T τ) := by
  unfold target
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem aux_lem_408 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0) (T : ℝ)
    (τ : G) (u : ℝ) :
    0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0)) ∧
      target γ ψ u0 T τ u ≤ 2 := by
  have aux_sym_8919 : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  unfold target
  split_ifs with h
  · obtain ⟨h0, hT⟩ := h
    have hb : 0 < u0 / (u0 + u) := div_pos hu0 (by linarith)
    have hb1 : u0 / (u0 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := abs_le.mp (aux_sym_8919 u)
    rw [max_eq_left h0]
    refine ⟨mul_nonneg hb.le (by linarith), by nlinarith, by nlinarith⟩
  · have h1 : 0 < u0 + max u 0 := by have := le_max_right u 0; linarith
    exact ⟨le_rfl, by positivity, by norm_num⟩

theorem measure_of_complex_norm_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ}
    (hu0 : 0 < u0) (T : ℝ) (τ : G) (a b : ℝ) :
    IntervalIntegrable (target γ ψ u0 T τ) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    (measurable_of_complex_lem_4 γ ψ u0 T τ).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨h0, -, h2⟩ := aux_lem_408 hψ hu0 T τ u
  show ‖target γ ψ u0 T τ u‖ ≤ 2
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h2

theorem le_of_complex_norm_lem_11 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T a u v : ℝ}
    (hu0 : 1 ≤ u0) (ha : 0 ≤ a) (hau : a ≤ u) (h_step_3958 : u ≤ T) (hav : a ≤ v) (h_step_37996 : v ≤ T)
    (τ : G) :
    |target γ ψ u0 T τ u - target γ ψ u0 T τ v| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |u - v| := by
  have aux_sym_8919 : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  have h_step_42436 : 0 < u0 := by linarith
  have hu : 0 ≤ u := ha.trans hau
  have aux_sym_6589 : 0 ≤ v := ha.trans hav
  rw [eq_of_complex_lem_1065 γ ψ u0 T τ hu h_step_3958, eq_of_complex_lem_1065 γ ψ u0 T τ aux_sym_6589 h_step_37996]
  set bu := u0 / (u0 + u) with hbu
  set bv := u0 / (u0 + v) with hbv
  set aux_sym_10261 := u0 / (u0 + a) with hba
  set aux_sym_9835 := (ψ τ * cexp (γ * u * I)).re with hgu
  set aux_sym_10943 := (ψ τ * cexp (γ * v * I)).re with h_step_13826
  have h_step_32998 := abs_le.mp (aux_sym_8919 u)
  have h_step_40803 : 0 ≤ aux_sym_10261 := div_nonneg h_step_42436.le (by linarith)
  have h_step_36761 : 0 ≤ bv := div_nonneg h_step_42436.le (by linarith)
  have h_step_44495 : |bu - bv| ≤ aux_sym_10261 * |u - v| := by
    have hp : 0 < (u0 + u) * (u0 + v) := mul_pos (by linarith) (by linarith)
    have e : bu - bv = u0 * (v - u) / ((u0 + u) * (u0 + v)) := by
      rw [hbu, hbv]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos h_step_42436, abs_of_pos hp, abs_sub_comm v u,
      div_le_iff₀ hp]
    have key : u0 ≤ aux_sym_10261 * ((u0 + u) * (u0 + v)) := by
      rw [hba, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h1 : u0 + a ≤ u0 + u := by linarith
      have h2 : 1 ≤ u0 + v := by linarith
      have h3 : (u0 + a) * 1 ≤ (u0 + u) * (u0 + v) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)
      nlinarith
    have hab := abs_nonneg (u - v)
    nlinarith
  have hguv : |aux_sym_9835 - aux_sym_10943| ≤ |γ| * |u - v| := by
    have e : aux_sym_9835 - aux_sym_10943 = (ψ τ * (cexp (γ * u * I) - cexp (γ * v * I))).re := by
      rw [hgu, h_step_13826, mul_sub, Complex.sub_re]
    rw [e]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have aux_sym_4200 : ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ |γ| * |u - v| := by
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
          mul_le_mul (hψ τ) aux_sym_4200 (norm_nonneg _) zero_le_one
      _ = |γ| * |u - v| := one_mul _
  have h_step_6374 : bv ≤ aux_sym_10261 := div_le_div_of_nonneg_left h_step_42436.le (by linarith) (by linarith)
  have h1 : |1 + aux_sym_9835| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : bu * (1 + aux_sym_9835) - bv * (1 + aux_sym_10943) = (bu - bv) * (1 + aux_sym_9835) + bv * (aux_sym_9835 - aux_sym_10943) := by ring
  rw [e]
  calc |(bu - bv) * (1 + aux_sym_9835) + bv * (aux_sym_9835 - aux_sym_10943)| ≤ |bu - bv| * |1 + aux_sym_9835| + bv * |aux_sym_9835 - aux_sym_10943| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h_step_36761]
    _ ≤ (aux_sym_10261 * |u - v|) * 2 + aux_sym_10261 * (|γ| * |u - v|) :=
        add_le_add (mul_le_mul h_step_44495 h1 (abs_nonneg _) (by positivity))
          (mul_le_mul h_step_6374 hguv (abs_nonneg _) h_step_40803)
    _ = (2 + |γ|) * aux_sym_10261 * |u - v| := by ring

theorem measurable_of_complex_lem_3 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) :
    Measurable (integralComplexFinsetDef γ ψ u0 T Δ R τ) := by
  unfold integralComplexFinsetDef
  exact Finset.measurable_sum _ fun r _ =>
    Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem integral_of_complex_lem_2 (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) {Δ : ℝ} (h_step_36501 : 0 < Δ) {R r : ℕ}
    (hr : r < R) (τ : G) {u : ℝ} (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < ((r : ℝ) + 1) * Δ) :
    integralComplexFinsetDef γ ψ u0 T Δ R τ u =
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ := by
  unfold integralComplexFinsetDef
  rw [Finset.sum_eq_single r]
  · rw [if_pos ⟨hu1, hu2⟩]
  · intro r' _ aux_sym_8036
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply aux_sym_8036
    have a1 : (r' : ℝ) < r + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_step_36501.le
      linarith
    have a2 : (r : ℝ) < r' + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_step_36501.le
      linarith
    have aux_sym_8407 : r' < r + 1 := by exact_mod_cast a1
    have aux_sym_6691 : r < r' + 1 := by exact_mod_cast a2
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h

theorem eq_zero_of_complex_lem_11 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) {u : ℝ}
    (hu : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ)) :
    integralComplexFinsetDef γ ψ u0 T Δ R τ u = 0 := by
  unfold integralComplexFinsetDef
  exact Finset.sum_eq_zero fun r hr => if_neg (hu r (Finset.mem_range.mp hr))

theorem integral_le_of_complex_norm_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_step_36501 : 0 < Δ) (r : ℕ) (τ : G) :
    0 ≤ (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ∧
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ≤ 2 := by
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hI := measure_of_complex_norm_lem (γ := γ) hψ hu0 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have h0 : 0 ≤ ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v :=
    intervalIntegral.integral_nonneg hle fun v _ => (aux_lem_408 hψ hu0 T τ v).1
  have h2 : (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) ≤
      ∫ _ in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hle hI intervalIntegrable_const
      fun v _ => (aux_lem_408 hψ hu0 T τ v).2.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  refine ⟨div_nonneg h0 h_step_36501.le, (div_le_iff₀ h_step_36501).mpr ?_⟩
  nlinarith

theorem le_of_complex_norm_lem_2 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_step_36501 : 0 < Δ) (R : ℕ) (τ : G) (u : ℝ) :
    0 ≤ integralComplexFinsetDef γ ψ u0 T Δ R τ u ∧ integralComplexFinsetDef γ ψ u0 T Δ R τ u ≤ 2 := by
  by_cases h : ∃ r < R, (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ
  · obtain ⟨r, hr, h1, h2⟩ := h
    rw [integral_of_complex_lem_2 γ ψ u0 T h_step_36501 hr τ h1 h2]
    exact integral_le_of_complex_norm_lem hψ hu0 T h_step_36501 r τ
  · have h' : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ) :=
      fun r hr hh => h ⟨r, hr, hh⟩
    rw [eq_zero_of_complex_lem_11 γ ψ u0 T Δ R τ h']
    norm_num

theorem integral_le_of_complex_norm_lem_3 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} (hu0 : 1 ≤ u0)
    (h_step_36501 : 0 < Δ) {r : ℕ} (h_step_16153 : ((r : ℝ) + 1) * Δ ≤ T) (τ : G) {u : ℝ}
    (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u ≤ ((r : ℝ) + 1) * Δ) :
    |(∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ - target γ ψ u0 T τ u| ≤
      (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
  have h_step_42436 : 0 < u0 := by linarith
  have hr0 : 0 ≤ (r : ℝ) * Δ := by positivity
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have aux_sym_989 : 0 ≤ u0 / (u0 + r * Δ) := div_nonneg h_step_42436.le (by linarith)
  set C := (2 + |γ|) * (u0 / (u0 + r * Δ)) * Δ with hC
  set AuxNs5709 := ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v with h_step_39728
  have hI := measure_of_complex_norm_lem (γ := γ) hψ h_step_42436 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have hbound : ∀ v ∈ Set.uIoc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ),
      ‖target γ ψ u0 T τ v - target γ ψ u0 T τ u‖ ≤ C := by
    intro v aux_sym_6589
    rw [Set.uIoc_of_le hle] at aux_sym_6589
    rw [Real.norm_eq_abs]
    refine (le_of_complex_norm_lem_11 hψ hu0 hr0 aux_sym_6589.1.le (aux_sym_6589.2.trans h_step_16153) hu1 (hu2.trans h_step_16153) τ).trans ?_
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) aux_sym_989)
    rw [abs_le]
    constructor <;> nlinarith [aux_sym_6589.1, aux_sym_6589.2]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => target γ ψ u0 T τ v - target γ ψ u0 T τ u) hbound
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hn
  have h_step_4843 : ((r : ℝ) + 1) * Δ - r * Δ = Δ := by ring
  rw [h_step_4843, Real.norm_eq_abs, abs_of_pos h_step_36501] at hn
  have e : AuxNs5709 / Δ - target γ ψ u0 T τ u = (AuxNs5709 - Δ * target γ ψ u0 T τ u) / Δ := by
    field_simp
  rw [e, abs_div, abs_of_pos h_step_36501, div_le_iff₀ h_step_36501]
  calc |AuxNs5709 - Δ * target γ ψ u0 T τ u| ≤ C * Δ := hn
    _ = (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) * Δ := by rw [hC]; ring

end aux_sym_10207.AuxNs1330.AuxNs1136
