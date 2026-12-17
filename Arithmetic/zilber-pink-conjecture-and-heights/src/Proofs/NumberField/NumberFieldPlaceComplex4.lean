import Mathlib
import Proofs.ZetaAndIdealCharacterConditions

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

open Complex in
private lemma complex_deriv_lem_183 {K : Type} [Field K] [NumberField K]
    (c : aux_sym_851 K) : Differentiable ℂ (fun s => (c.aux_sym_146 s)⁻¹) := by
  have h_step_55675 : (fun s => (c.aux_sym_146 s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.aux_sym_4017.card) * (Gammaℝ (s + 1))⁻¹ ^ c.aux_sym_4017.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [aux_sym_851.aux_sym_146, mul_inv, inv_pow]
  rw [h_step_55675]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

open Complex in
private lemma ne_zero_of_complex_lem_38 {K : Type} [Field K] [NumberField K] (c : aux_sym_851 K)
    (s : ℂ) (hs : 0 < s.re) : c.aux_sym_146 s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold aux_sym_851.aux_sym_146
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem norm_le_of_number_field_lem_9 (hH : numberFieldComplexDerivDef_4) {K : Type} [Field K]
    [NumberField K] (c : aux_sym_851 K) (hc : ¬ c.aux_sym_72) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ‖c.complexCoeffDef s‖ ≤ B := by
  obtain ⟨⟨ξ, h_step_6483, hξ, h_step_10678⟩, -⟩ := hH K c
  obtain ⟨h_step_28908, -⟩ := h_step_10678 hc
  set g : ℂ → ℂ := fun s => (c.aux_sym_146 s)⁻¹ with h_step_39327
  have hgd : Differentiable ℂ g := complex_deriv_lem_183 c
  set h : ℂ → ℂ := fun s => ξ s * g s with h_step_20419
  have h_step_3438 : Differentiable ℂ h := h_step_6483.mul hgd
  have h_step_23650 : h 1 = 0 := by simp [h_step_20419, h_step_28908]
  set u : ℂ → ℂ := dslope h 1 with h_step_24134
  have hud : Differentiable ℂ u := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 h_step_3438.differentiableOn
  have h_step_53755 : ∀ s, (s - 1) * u s = h s := by
    intro s
    have := sub_smul_dslope_of_zero h_step_23650 s
    simpa [smul_eq_mul] using this
  have hL : ∀ s : ℂ, 1 < s.re → s * c.complexCoeffDef s = u s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h1
      have : s = 1 := sub_eq_zero.1 h1
      rw [this] at hs; simp at hs
    have hgf : c.aux_sym_146 s * g s = 1 :=
      mul_inv_cancel₀ (ne_zero_of_complex_lem_38 c s (by linarith))
    have key : (s - 1) * (s * c.complexCoeffDef s) = (s - 1) * u s := by
      calc (s - 1) * (s * c.complexCoeffDef s)
          = s * (s - 1) * c.complexCoeffDef s * (c.aux_sym_146 s * g s) := by rw [hgf]; ring
        _ = ξ s * g s := by rw [hξ s hs]; ring
        _ = (s - 1) * u s := (h_step_53755 s).symm
    exact mul_left_cancel₀ hs1 key
  have hcont : ContinuousOn (fun t : ℝ => u (t : ℂ)) (Set.Icc 1 2) :=
    (hud.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 aux_sym_4074 => ?_⟩
  have aux_sym_8919 : 1 < (s : ℂ).re := by simpa using hs1
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.le, aux_sym_4074⟩
  have hb : ‖u (s : ℂ)‖ ≤ C := hC s hmem
  have heq := hL s aux_sym_8919
  have hnorm : ‖(s : ℂ)‖ * ‖c.complexCoeffDef s‖ = ‖u (s : ℂ)‖ := by
    rw [← norm_mul, heq]
  have h_step_26986 : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [h_step_26986] at hnorm
  have h0 : 0 ≤ ‖c.complexCoeffDef s‖ := norm_nonneg _
  nlinarith

end aux_sym_28

end AuxNs3766

end AuxNs288
