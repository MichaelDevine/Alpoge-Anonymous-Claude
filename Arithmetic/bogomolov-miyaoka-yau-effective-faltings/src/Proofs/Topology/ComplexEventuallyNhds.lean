import Mathlib

open Complex Filter Topology Set

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.ComplexEventuallyNs

def complexDef_280 (u : ℂ) : Prop := 0 < u.re ∨ (u.re = 0 ∧ 0 < u.im)

private def auxDef_11995 (ψ : ℝ) : Prop := 0 < Real.cos ψ ∨ (Real.cos ψ = 0 ∧ 0 < Real.sin ψ)

theorem iff_of_complex_lem_62 {u : ℂ} (hu : u ≠ 0) : complexDef_280 (-u) ↔ ¬complexDef_280 u := by
  unfold complexDef_280
  simp only [neg_re, neg_im, neg_pos, neg_eq_zero]
  constructor
  · rintro (h | ⟨h0, h⟩) (h' | ⟨h_step_51736, h'⟩) <;> linarith
  · intro h
    rcases lt_trichotomy u.re 0 with hr | hr | hr
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      rcases lt_trichotomy u.im 0 with hi | hi | hi
      · exact hi
      · exact absurd (Complex.ext hr hi) hu
      · exact absurd (Or.inr ⟨hr, hi⟩) h
    · exact absurd (Or.inl hr) h

private theorem exp_iff_of_complex_lem {v : ℂ} (aux_sym_6589 : v ≠ 0) (t : ℝ) :
    complexDef_280 (exp (t * I) * v) ↔ auxDef_11995 (t + arg v) := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 aux_sym_6589
  have he : exp (t * I) * v = (‖v‖ : ℂ) * exp (((t + arg v : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [he]
  unfold complexDef_280 auxDef_11995
  simp only [re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    mul_pos_iff_of_pos_left hr, mul_eq_zero, hr.ne', false_or]

private theorem aux_iff_lem_2042 (ψ : ℝ) (n : ℤ) :
    auxDef_11995 (ψ - n * (2 * Real.pi)) ↔ auxDef_11995 ψ := by
  simp only [auxDef_11995, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private theorem aux_iff_lem_1487 {ψ : ℝ} (h1 : -(Real.pi / 2) < ψ) (h2 : ψ ≤ Real.pi + Real.pi / 2) :
    auxDef_11995 ψ ↔ ψ ≤ Real.pi / 2 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases h2.lt_or_eq with h2 | h2
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt h2
      rcases h with h | ⟨h, _⟩ <;> linarith
    · subst h2
      have hc : Real.cos (Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two]; simp
      have hs : Real.sin (Real.pi + Real.pi / 2) = -1 := by
        rw [Real.sin_add_pi_div_two]; simp
      rcases h with h | ⟨_, h⟩ <;> linarith
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨h1, h⟩)
    · subst h
      exact Or.inr ⟨Real.cos_pi_div_two, by rw [Real.sin_pi_div_two]; exact one_pos⟩

private theorem aux_le_lem_159 (ψ : ℝ) :
    ∃ n : ℤ, -(Real.pi / 2) < ψ - n * (2 * Real.pi) ∧ ψ - n * (2 * Real.pi) ≤ Real.pi + Real.pi / 2 := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-(Real.pi / 2)) ψ
  rw [← self_sub_toIocDiv_mul] at h
  exact ⟨_, h.1, by linarith [h.2]⟩

theorem exp_of_complex_lem_3 {v : ℂ} (aux_sym_6589 : v ≠ 0) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hca : c ≤ a + Real.pi) (ha : complexDef_280 (exp (a * I) * v)) (hb : ¬complexDef_280 (exp (b * I) * v)) :
    ¬complexDef_280 (exp (c * I) * v) := by
  rw [exp_iff_of_complex_lem aux_sym_6589] at ha hb ⊢
  obtain ⟨n, h1, h2⟩ := aux_le_lem_159 (a + arg v)
  have ha' := (aux_iff_lem_2042 (a + arg v) n).2 ha
  rw [aux_iff_lem_1487 h1 h2] at ha'
  have hb' : ¬auxDef_11995 (b + arg v - n * (2 * Real.pi)) := fun h =>
    hb ((aux_iff_lem_2042 (b + arg v) n).1 h)
  rw [aux_iff_lem_1487 (ψ := b + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hb'
  intro hc
  have hc' := (aux_iff_lem_2042 (c + arg v) n).2 hc
  rw [aux_iff_lem_1487 (ψ := c + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hc'
  exact hb' (by linarith)

theorem eventually_nhds_iff_of_complex_lem_2 (v : ℂ) (a : ℝ) :
    ∀ᶠ b : ℝ in 𝓝[≤] a, (complexDef_280 (exp (b * I) * v) ↔ complexDef_280 (exp (a * I) * v)) := by
  rcases eq_or_ne v 0 with rfl | aux_sym_6589
  · exact Eventually.of_forall fun _ => by simp only [mul_zero]
  obtain ⟨n, h1, h2⟩ := aux_le_lem_159 (a + arg v)
  have h_step_7688 : ∀ ε : ℝ, 0 < ε → ε ≤ a + arg v - n * (2 * Real.pi) + Real.pi / 2 →
      (Real.pi / 2 < a + arg v - n * (2 * Real.pi) → ε ≤ a + arg v - n * (2 * Real.pi) - Real.pi / 2) →
      ∀ᶠ b : ℝ in 𝓝[≤] a, (complexDef_280 (exp (b * I) * v) ↔ complexDef_280 (exp (a * I) * v)) := by
    intro ε hε aux_sym_3785 hε2
    filter_upwards [Ioc_mem_nhdsLE (show a - ε < a by linarith)] with b hb
    rw [exp_iff_of_complex_lem aux_sym_6589, exp_iff_of_complex_lem aux_sym_6589, ← aux_iff_lem_2042 (b + arg v) n,
      ← aux_iff_lem_2042 (a + arg v) n, aux_iff_lem_1487 h1 h2,
      aux_iff_lem_1487 (ψ := b + arg v - n * (2 * Real.pi)) (by linarith [hb.1]) (by linarith [hb.2])]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      linarith [hε2 h', hb.1]
    · intro h
      linarith [hb.2]
  by_cases hψ : a + arg v - n * (2 * Real.pi) ≤ Real.pi / 2
  · exact h_step_7688 _ (by linarith) le_rfl (fun h => absurd hψ (not_le.2 h))
  · push Not at hψ
    exact h_step_7688 _ (by linarith) (by linarith [Real.pi_pos]) (fun _ => le_rfl)

end aux_sym_5167.aux_sym_7962.AuxNs5779.ComplexEventuallyNs
