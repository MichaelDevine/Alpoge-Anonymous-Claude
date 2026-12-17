module

public import Mathlib

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology Set

noncomputable def auxDef_7455 (T v : ℝ) : ℝ :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

noncomputable def auxDef_2605 (T v : ℝ) : ℝ :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem deriv_lem_19 (z : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have aux_sym_8036 : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have aux_sym_398 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq aux_sym_398
    · have aux_sym_398 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun z => z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq aux_sym_398 using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne aux_sym_8036 (by fun_prop) (by fun_prop)
  · exact aux_sym_8036 z hz

theorem deriv_lem_26 (T v : ℝ) : HasDerivAt (auxDef_7455 T) (auxDef_2605 T v) v := by
  have aux_sym_7472 : HasDerivAt (fun v => 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((deriv_lem_19 _).comp v aux_sym_7472).const_mul 4 using 1
  · ext w
    simp [auxDef_7455, Function.comp]
  · simp only [auxDef_2605]
    ring

theorem continuous_lem_142 (T : ℝ) : Continuous (auxDef_7455 T) := by
  unfold auxDef_7455
  fun_prop

theorem continuous_lem_218 (T : ℝ) : Continuous (auxDef_2605 T) := by
  unfold auxDef_2605
  fun_prop

theorem aux_eq_zero_lem_1014 {T v : ℝ} (h : v ≤ T) : auxDef_7455 T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [auxDef_7455, max_eq_right h1]

theorem aux_eq_zero_lem_1752 {T v : ℝ} (h : v ≤ T) : auxDef_2605 T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [auxDef_2605, max_eq_right h1]

theorem aux_le_lem_7969 (T v : ℝ) :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos (T - v)]) zero_le_one⟩

theorem aux_le_lem_4038 (T v : ℝ) : 0 ≤ auxDef_7455 T v ∧ auxDef_7455 T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := aux_le_lem_7969 T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold auxDef_7455; positivity, by unfold auxDef_7455; linarith⟩

theorem aux_le_lem_922 (T v : ℝ) :
    0 ≤ auxDef_2605 T v ∧ auxDef_2605 T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := aux_le_lem_7969 T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := Real.exp_pos (T - v)
  refine ⟨by unfold auxDef_2605; positivity, ?_⟩
  unfold auxDef_2605
  nlinarith

theorem aux_le_lem_746 {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ auxDef_7455 t v - auxDef_7455 t' v ∧ auxDef_7455 t v - auxDef_7455 t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have aux_sym_989 : 0 ≤ b := le_max_right _ _
  have aux_sym_4153 : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have h_step_32201 : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ aux_sym_989 hba 3
  simp only [auxDef_7455]
  constructor <;> nlinarith

theorem aux_eq_lem_3058 (T u : ℝ) : auxDef_7455 T (u + T) = auxDef_7455 0 u := by
  simp only [auxDef_7455]
  ring_nf

theorem aux_eq_lem_12060 (T u : ℝ) : auxDef_2605 T (u + T) = auxDef_2605 0 u := by
  simp only [auxDef_2605]
  ring_nf

end aux_sym_9833
