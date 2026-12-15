module
public import Proofs.AbelianHeights.AbelianHeights86
public import Proofs.AbelianHeights.LogHeightDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma abelian_heights_eq_lem_390 (g : ℕ) (hg : 2 ≤ g) :
    ((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) = (g : ℝ) * abelianHeightsDef_282 g - 2 := by
  have h2 : 2 ≤ g * abelianHeightsDef_282 g := by
    have : 1 ≤ abelianHeightsDef_282 g := by unfold abelianHeightsDef_282; omega
    nlinarith
  push_cast [h2]
  ring

theorem abelian_heights_prop_lem_726 (hθ : IsWittSubspaceExistsPred146) (hS : IsAbelianHeightsExistsPred288)
    (hA : IsMatrixExistsPred106) (hR : IsAbelianHeightsNeZeroPred16) : IsAbsExistsPred360 := by
  intro g hg
  obtain ⟨M₀, h_step_hyp_8892, h_sum_mem_hyp_130⟩ := hθ g hg
  refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd ε hε => ?_⟩
  obtain ⟨𝒞, b, h_eq_hyp_1070, h_step_hyp_7826⟩ := h_sum_mem_hyp_130 M hM hdvd
  obtain ⟨D, hD⟩ := hA 𝒞 g M h_eq_hyp_1070
  have hg0 : 0 < g := by omega
  have hC : ∀ d : ℕ, ∃ C : ℝ,
      𝒞.WittSubspaceNs914 g (g * abelianHeightsDef_282 g - 2) (D * d) ε fun D _ => g * D + C :=
    fun d => hS 𝒞 g (g * abelianHeightsDef_282 g - 2) b hg0 h_step_hyp_7826 (D * d) ε hε
  choose C h_step_hyp_9860 using hC
  refine ⟨fun d => d * C d, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨h_step_hyp_15222, h_step_hyp_9786, value, c, hc, zmodDef_48⟩ := h_eq_hyp_1070.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, h_eq_hyp_7034⟩ := zmodDef_48 τ hτ
  have h_exists_hyp_344 : ∃ f, matrixDetMatrixDef_8 M τ f ≠ 0 := by
    refine ⟨h_step_hyp_9786 f₀, fun h => hf₀ ?_⟩
    rw [h_eq_hyp_7034 f₀, h, mul_zero]
  have hy' : IsAbelianHeightsExistsPred10 (i.comp (algebraMap L L')) (matrixDef_668 M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', val_fld_4770, val_fld_2292, y'', κ, hi'', IsPolyCoeffNatDegLePred6, hκ, hy0, hrel, hΔ, hW⟩ :=
    hD τ hτ h_exists_hyp_344 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨h_step_hyp_16846, h_eq_hyp_8678⟩ := hw
  have h_ne_zero_hyp_848 : h_step_hyp_16846 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := h_exists_hyp_344
    exact hf (by rw [h_eq_hyp_8678]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.abelianHeightsDef_86 (y ∘ val_fld_4770) y'') (𝒞.W f) with hw₁
  have h_step_hyp_41972 : abelianHeightsDef_280 L w₁ = abelianHeightsDef_280 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i val_fld_2292 w₁ w (κ * h_step_hyp_16846) hi'' (mul_ne_zero hκ h_ne_zero_hyp_848) ?_
    intro f
    rw [hw₁, hW f, h_eq_hyp_8678]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have h_lt_hyp_842 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have h_finrank_hyp_4 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have h_finrank_le_hyp_42 : finrank ℚ L'' ≤ D * d := by
    rw [h_finrank_hyp_4, mul_comm D]
    exact Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6
  have matrix_linear_exists_lem_1318 : y ∘ val_fld_4770 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (val_fld_4770.symm a)
    simpa using this
  have hB := h_step_hyp_9860 d L L'' h_finrank_le_hyp_42 (y ∘ val_fld_4770) y'' hrel hΔ matrix_linear_exists_lem_1318
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  have h_step_hyp_57284 : abelianHeightsDef_280 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * abelianHeightsDef_280 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_finrank_lt_hyp_30 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_step_hyp_57284, h_finrank_hyp_4]
    push_cast
    field_simp
  rw [← h_step_hyp_41972, key]
  change _ ≤ _ + (d : ℝ) * C d
  have hB' := mul_le_mul_of_nonneg_left hB h_lt_hyp_842.le
  have matrix_linear_eq_lem_5150 : (d : ℝ) * ((((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) + ε) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + C d)) =
      (((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) + ε) * logHeight y + g * Real.log |(discr L : ℝ)| +
        d * C d := by
    field_simp
    ring
  rw [matrix_linear_eq_lem_5150, abelian_heights_eq_lem_390 g hg] at hB'
  linarith

end Arithmetic2.AbelianHeights
