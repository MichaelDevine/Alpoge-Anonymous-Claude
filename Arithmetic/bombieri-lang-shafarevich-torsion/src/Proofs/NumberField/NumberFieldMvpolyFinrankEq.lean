module
public import Proofs.NumberField.NumberFieldMvpolyMatrix24
public import Proofs.NumberField.NumberFieldMatrixFinrank16

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module

private lemma aux_eq_lem_2204 (g : ℕ) (hg : 2 ≤ g) :
    ((g * auxDef_4242 g - 2 : ℕ) : ℝ) = (g : ℝ) * auxDef_4242 g - 2 := by
  have h2 : 2 ≤ g * auxDef_4242 g := by
    have : 1 ≤ auxDef_4242 g := by unfold auxDef_4242; omega
    nlinarith
  push_cast [h2]
  ring

theorem aux_lem_32907 (hθ : auxDef_7227) (hS : auxDef_14090)
    (hA : numberFieldMatrixFinrankDef_10) (hR : numberFieldRingHomAlgHomDef_7) : auxDef_13178 := by
  intro g hg
  obtain ⟨M₀, h_step_7816, h_step_42518⟩ := hθ g hg
  refine ⟨M₀, h_step_7816, fun M hM hdvd ε hε => ?_⟩
  obtain ⟨𝒞, b, h_step_6216, h_step_6888⟩ := h_step_42518 M hM hdvd
  obtain ⟨D, hD⟩ := hA 𝒞 g M h_step_6216
  have hg0 : 0 < g := by omega
  have hC : ∀ d : ℕ, ∃ C : ℝ,
      𝒞.AuxNs5247 g (g * auxDef_4242 g - 2) (D * d) ε fun D _ => g * D + C :=
    fun d => hS 𝒞 g (g * auxDef_4242 g - 2) b hg0 h_step_6888 (D * d) ε hε
  choose C h_step_8670 using hC
  refine ⟨fun d => d * C d, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨h_step_13449, h_step_8610, value, c, hc, aux_sym_1515⟩ := h_step_6216.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_step_40416⟩ := aux_sym_1515 τ hτ
  have h_step_42791 : ∃ f, auxDef_8630 M τ f ≠ 0 := by
    refine ⟨h_step_8610 f₀, fun h => hf₀ ?_⟩
    rw [h_step_40416 f₀, h, mul_zero]
  have hy' : ringHomComplexDef_4 (i.comp (algebraMap L L')) (matrixComplexDef_138 M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', aux_sym_7857, aux_sym_3847, y'', κ, hi'', aux_sym_8921, hκ, hy0, hrel, hΔ, hW⟩ :=
    hD τ hτ h_step_42791 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_step_14848, h_step_49592⟩ := hw
  have h_step_24028 : h_step_14848 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_step_42791
    exact hf (by rw [h_step_49592]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y'') (𝒞.W f) with hw₁
  have h_step_37024 : numberFieldFinrankDef_41 L w₁ = numberFieldFinrankDef_41 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i aux_sym_3847 w₁ w (κ * h_step_14848) hi'' (mul_ne_zero hκ h_step_24028) ?_
    intro f
    rw [hw₁, hW f, h_step_49592]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have h_step_21006 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_step_7012 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_step_13311 : finrank ℚ L'' ≤ D * d := by
    rw [h_step_7012, mul_comm D]
    exact Nat.mul_le_mul_left _ aux_sym_8921
  have aux_sym_9449 : y ∘ aux_sym_7857 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (aux_sym_7857.symm a)
    simpa using this
  have hB := h_step_8670 d L L'' h_step_13311 (y ∘ aux_sym_7857) y'' hrel hΔ aux_sym_9449
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  have h_step_50696 : numberFieldFinrankDef_41 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * numberFieldFinrankDef_41 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_step_54757 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_step_50696, h_step_7012]
    push_cast
    field_simp
  rw [← h_step_37024, key]
  change _ ≤ _ + (d : ℝ) * C d
  have hB' := mul_le_mul_of_nonneg_left hB h_step_21006.le
  have aux_sym_4200 : (d : ℝ) * ((((g * auxDef_4242 g - 2 : ℕ) : ℝ) + ε) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + C d)) =
      (((g * auxDef_4242 g - 2 : ℕ) : ℝ) + ε) * logHeight y + g * Real.log |(discr L : ℝ)| +
        d * C d := by
    field_simp
    ring
  rw [aux_sym_4200, aux_eq_lem_2204 g hg] at hB'
  linarith

end aux_sym_5167.aux_sym_6953
