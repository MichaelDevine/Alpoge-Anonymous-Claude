module
public import Proofs.NumberField.NumberFieldMvpolyPoly13

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 NumberField

theorem aux_le_lem_6125 (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (aux_sym_1105 d : ℝ) := by
  unfold aux_sym_1105
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem aux_le_lem_6002 (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (aux_sym_1105 d : ℝ) := by
  unfold aux_sym_1105
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem aux_lem_3084 : auxDef_10301 := by
  intro h_step_46825 hMin h_step_54901 h_step_46992 F _ _ d hd
  have hX : 0 ≤ numberFieldLogDef_31 F := zero_le_one.trans (le_of_number_field_lem_57 F)
  obtain ⟨θ, aux_sym_8921, hθ⟩ := h_step_46825 F d hd
  obtain ⟨f, h_step_16576, hfd, aux_sym_5102, hind, h_step_34069⟩ := hMin F d θ hd aux_sym_8921 hθ
  obtain ⟨Δ, aux_sym_8036, h_step_20222, h_step_40255, h_step_40667⟩ := h_step_54901 F d θ f hd h_step_16576 hfd aux_sym_5102 hind hθ
  choose c hc using h_step_40667
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have aux_sym_1264 : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c aux_sym_1264
  have aux_sym_8282 : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := h_step_16576
      poly_fld_7 := hfd
      root := aux_sym_5102
      indep := hind
      aux_sym_1393 := h_step_20222
      ne := aux_sym_8036
      fld_2610 := le_trans h_step_40255 (mul_le_mul_of_nonneg_right (aux_le_lem_6125 d) hX)
      coeff_fld_4 := h_step_34069
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (aux_le_lem_6002 d) hX)
      coord := fun x => by rw [aux_sym_8282]; exact hc x
      log_fld_19 := fun x a => by
        rw [aux_sym_8282]
        exact h_step_46992 F d θ f Δ hd h_step_16576 hfd aux_sym_5102 hind hθ aux_sym_8036 h_step_40255 x (c x) (hc x) a }

end aux_sym_5167
