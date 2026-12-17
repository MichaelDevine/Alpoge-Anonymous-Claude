import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma complex_deriv_lem_183 (c : aux_sym_851 K) :
    Differentiable ℂ (fun s => (c.aux_sym_146 s)⁻¹) := by
  have h_step_55675 : (fun s => (c.aux_sym_146 s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.aux_sym_4017.card) * (Gammaℝ (s + 1))⁻¹ ^ c.aux_sym_4017.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [aux_sym_851.aux_sym_146, mul_inv, inv_pow]
  rw [h_step_55675]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

private lemma ne_zero_of_complex_lem_38 (c : aux_sym_851 K) (s : ℂ)
    (hs : 0 < s.re) : c.aux_sym_146 s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold aux_sym_851.aux_sym_146
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

open scoped Classical in
theorem complex_deriv_lem_106 (hhk : numberFieldComplexDerivDef_4) (c : aux_sym_851 K) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = (if c.aux_sym_72 then s - 1 else 1) * c.complexCoeffDef s := by
  obtain ⟨⟨ξ, h_step_6483, hξ, h_step_10678⟩, ⟨f₀, h_step_42385, h_step_33314, -⟩⟩ := hhk K c
  by_cases hc : c.aux_sym_72
  · refine ⟨f₀, h_step_42385, fun s hs => ?_⟩
    simp only [hc, ↓reduceIte]
    exact h_step_33314 s hs
  · obtain ⟨h_step_28908, h_step_12211⟩ := h_step_10678 hc
    set g : ℂ → ℂ := fun s => (c.aux_sym_146 s)⁻¹ with h_step_39327
    have hgd : Differentiable ℂ g := complex_deriv_lem_183 c
    set h : ℂ → ℂ := fun s => ξ s * g s with h_step_20419
    have h_step_3438 : Differentiable ℂ h := h_step_6483.mul hgd
    have aux_sym_8602 : h 0 = 0 := by simp [h_step_20419, h_step_12211]
    have h_step_23650 : h 1 = 0 := by simp [h_step_20419, h_step_28908]
    set u : ℂ → ℂ := dslope h 0 with h_step_24134
    have hud : Differentiable ℂ u := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 h_step_3438.differentiableOn
    have h_step_53755 : ∀ s, s * u s = h s := by
      intro s
      have := sub_smul_dslope_of_zero aux_sym_8602 s
      simpa [smul_eq_mul] using this
    have hu1 : u 1 = 0 := by
      rw [h_step_24134, dslope_of_ne _ one_ne_zero, slope_def_field, h_step_23650, aux_sym_8602]
      simp
    refine ⟨dslope u 1, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hud.differentiableOn
    · intro s hs
      simp only [hc, ↓reduceIte, one_mul]
      have hΛ : (s - 1) * dslope u 1 s = u s := by
        have := sub_smul_dslope_of_zero hu1 s
        simpa [smul_eq_mul] using this
      have hs0 : s ≠ 0 := by
        intro h0; rw [h0] at hs; simp at hs; linarith
      have hs1 : s - 1 ≠ 0 := by
        intro h1
        have : s = 1 := sub_eq_zero.1 h1
        rw [this] at hs; simp at hs
      have hgf : c.aux_sym_146 s * g s = 1 :=
        mul_inv_cancel₀ (ne_zero_of_complex_lem_38 c s (by linarith))
      have key : s * (s - 1) * dslope u 1 s = s * (s - 1) * c.complexCoeffDef s := by
        calc s * (s - 1) * dslope u 1 s = s * u s := by rw [← hΛ]; ring
          _ = h s := h_step_53755 s
          _ = ξ s * g s := rfl
          _ = s * (s - 1) * c.complexCoeffDef s * (c.aux_sym_146     s * g s) := by rw [hξ s hs]; ring
          _ = s * (s - 1) * c.complexCoeffDef s := by rw [hgf, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) key

end

end AuxNs288.AuxNs3937
