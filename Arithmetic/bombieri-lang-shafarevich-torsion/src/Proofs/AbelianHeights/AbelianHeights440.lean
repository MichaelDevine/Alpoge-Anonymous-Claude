module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTotPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma Cone.AbelianHeightsNs38.abelian_heights_prop_lem_440 {𝒞 : Cone} {s N : ℕ} (h : 𝒞.AbelianHeightsNs38 s)
    (hsN : s ≤ N) : 𝒞.AbelianHeightsNs38 N := by
  have IsConvexMeasureExistsPred82 : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard, h_ideal_mem_hyp_38, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_hyp_2504⟩ := h
  refine ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard.trans hsN,
    fun G hG => ⟨(h_ideal_mem_hyp_38 G hG).1.trans hsN, fun a => ((h_ideal_mem_hyp_38 G hG).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans IsConvexMeasureExistsPred82⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans IsConvexMeasureExistsPred82⟩,
    fun α i => ⟨(h_mem_hyp_2504 α i).1.trans hsN, fun a => ((h_mem_hyp_2504 α i).2 a).trans IsConvexMeasureExistsPred82⟩⟩

private lemma Cone.AbelianHeightsNs38.abelian_heights_le_lem_366 {𝒞 : Cone} {s : ℕ} (h : 𝒞.AbelianHeightsNs38 s) : 𝒞.k₁ ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -, -, -⟩ := h
  exact hk

private lemma abelian_heights_eq_lem_2402 (g : ℕ) (hg : 2 ≤ g) :
    ((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) = (g : ℝ) * abelianHeightsDef_282 g - 2 := by
  have h2 : 2 ≤ g * abelianHeightsDef_282 g := by
    have : 1 ≤ abelianHeightsDef_282 g := by unfold abelianHeightsDef_282; omega
    nlinarith
  push_cast [h2]
  ring

private lemma abelian_heights_le_lem_598 (G g k : ℕ) (hk : k ≤ G) :
    G ≤ G + g + g * G + 1 ∧ g ≤ G + g + g * G + 1 ∧ g * k - 2 ≤ G + g + g * G + 1 := by
  have : g * k ≤ g * G := Nat.mul_le_mul_left g hk
  refine ⟨by omega, by omega, by omega⟩

theorem abelian_heights_eq_lem_1300 : IsPolynomialRingsEqPred692 := by
  intro G M₀ F C hθ hS hA hR g hg
  obtain ⟨hpos, h_sum_mem_hyp_130⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, b, hbG, h_eq_hyp_1070, hsize, h_step_hyp_7826⟩ := h_sum_mem_hyp_130 M hM hdvd
  have hg0 : 0 < g := by omega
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
    hA 𝒞 g M (G (g + M)) h_eq_hyp_1070 hsize τ hτ h_exists_hyp_344 L (i.comp (algebraMap L L')) y hy'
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
  have h_finrank_le_hyp_42 : finrank ℚ L'' ≤ F (G (g + M)) * d := by
    rw [h_finrank_hyp_4, mul_comm (F (G (g + M)))]
    exact Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6
  have matrix_linear_exists_lem_1318 : y ∘ val_fld_4770 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (val_fld_4770.symm a)
    simpa using this
  have hk : abelianHeightsDef_282 g ≤ G (g + M) := h_eq_hyp_1070.1 ▸ hsize.abelian_heights_le_lem_366
  obtain ⟨h1, h2, h3⟩ := abelian_heights_le_lem_598 (G (g + M)) g (abelianHeightsDef_282 g) hk
  have hB := hS 𝒞 g (g * abelianHeightsDef_282 g - 2) b (G (g + M) + g + g * G (g + M) + 1)
    (fun _ => G (g + M)) (hsize.abelian_heights_prop_lem_440 h1) hg0 h2 h3 (hbG.trans h1) h_step_hyp_7826
    (F (G (g + M)) * d) n h1 L L'' h_finrank_le_hyp_42 (y ∘ val_fld_4770) y'' hrel hΔ matrix_linear_exists_lem_1318
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℝ) with hK
  have h_step_hyp_57284 : abelianHeightsDef_280 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * abelianHeightsDef_280 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have h_finrank_lt_hyp_30 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [h_step_hyp_57284, h_finrank_hyp_4]
    push_cast
    field_simp
  rw [← h_step_hyp_41972, key]
  change _ ≤ _ + ((d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB h_lt_hyp_842.le
  have matrix_linear_eq_lem_5150 : (d : ℝ) * ((((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * abelianHeightsDef_282 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [matrix_linear_eq_lem_5150, abelian_heights_eq_lem_2402 g hg] at hB'
  linarith

end Arithmetic2.AbelianHeights
