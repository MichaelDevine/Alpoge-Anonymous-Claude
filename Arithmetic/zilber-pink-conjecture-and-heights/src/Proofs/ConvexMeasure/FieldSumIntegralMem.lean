module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemIntegralPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

theorem sum_integral_mem_lem_28 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : FilteredRingGrading 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : ConvexMeasureNs1194 y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, h_coeff_eq_hyp_10⟩ := PlacedTensorLiouville.ConvexMeasureNs1194.convex_measure_eq_lem_4710 hδ my (le_refl ⌊R / δ⌋₊)
  have h_eq_hyp_9734 : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (PlacedTensorLiouville.ConvexMeasureNs1194.convex_measure_le_lem_4 my a)
  rw [h_eq_hyp_9734]
  refine PlacedTensorLiouville.sum_mem_of_integral_lem hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_coeff_eq_hyp_10]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

theorem sum_integral_mem_lem_26 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : FilteredRingGrading 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : ConvexMeasureNs1194 y δ R) (witt_subspace_eq_lem_2366 : ConvexMeasureNs1194 z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (PlacedTensorLiouville.WittSubspaceNs50.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, h_coeff_eq_hyp_10⟩ := PlacedTensorLiouville.ConvexMeasureNs1194.convex_measure_eq_lem_4710 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29724⟩ := PlacedTensorLiouville.ConvexMeasureNs1194.convex_measure_eq_lem_4710 hδ witt_subspace_eq_lem_2366 (le_refl ⌊R / δ⌋₊)
  have h_eq_hyp_9734 : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (PlacedTensorLiouville.WittSubspaceNs50.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (PlacedTensorLiouville.ConvexMeasureNs1194.convex_measure_eq_lem_718 hδ my witt_subspace_eq_lem_2366 c)
  rw [h_eq_hyp_9734]
  refine PlacedTensorLiouville.sum_mem_of_integral_lem hδ (fun i : ℤ => χ (PlacedTensorLiouville.WittSubspaceNs50.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have matrix_linear_eq_lem_13028 : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_step_hyp_29724]
      exact IsConvexMeasureExistsPred82.anti (by omega)
    have h1 : PlacedTensorLiouville.WittSubspaceNs50.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := PlacedTensorLiouville.WittSubspaceNs50.abs_le_lem_564 hY IsConvexMeasureExistsPred82.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [h_coeff_eq_hyp_10, matrix_linear_eq_lem_13028, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [PlacedTensorLiouville.WittSubspaceNs50.abs_lt_lem_342 IsConvexMeasureExistsPred82 hi, hbot]

theorem integral_prop_lem {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : FilteredRingGrading 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (h_le_hyp_14022 : δ ≤ R)
    (my : ConvexMeasureNs1194 y δ R) (witt_subspace_eq_lem_2366 : ConvexMeasureNs1194 z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr h_le_hyp_14022
  obtain ⟨q, hq, hqb⟩ := PlacedTensorLiouville.log_le_lem_1050 hx
  obtain ⟨hY, h_coeff_eq_hyp_10⟩ := PlacedTensorLiouville.ConvexMeasureNs1194.convex_measure_eq_lem_4710 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29724⟩ := PlacedTensorLiouville.ConvexMeasureNs1194.convex_measure_eq_lem_4710 hδ witt_subspace_eq_lem_2366 (le_refl ⌊R / δ⌋₊)
  have h_eq_hyp_1326 := PlacedTensorLiouville.WittSubspaceNs50.sum_le_lem_928 hY IsConvexMeasureExistsPred82 hq (h_coeff_eq_hyp_10.trans h_step_hyp_29724.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at h_eq_hyp_1326
  beta_reduce at h_eq_hyp_1326
  rw [sum_integral_mem_lem_28 χ hbot htop hδ my, sum_integral_mem_lem_28 χ hbot htop hδ witt_subspace_eq_lem_2366,
    sum_integral_mem_lem_26 χ hbot htop hδ my witt_subspace_eq_lem_2366]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have h_tendsto_hyp_12 : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left h_eq_hyp_1326 hδ.le
  have h5 := mul_le_mul_of_nonneg_left h_tendsto_hyp_12 he
  nlinarith [h4, h5]

end AnalyticZeroFree.Field
