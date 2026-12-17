module
public import Proofs.Measure.MeasureIntegralFilterEq8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355

theorem integral_finset_mem_lem_3 {𝔏 : Type} [aux_sym_7861 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : aux_sym_6440 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : AuxNs3783 y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, h_step_7364⟩ := aux_sym_4249.AuxNs3783.aux_eq_lem_10484 hδ my (le_refl ⌊R / δ⌋₊)
  have h_step_55675 : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (aux_sym_4249.AuxNs3783.aux_lem_115 my a)
  rw [h_step_55675]
  refine aux_sym_4249.integral_sum_eq_of_finset_lem_2 hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_step_7364]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

theorem integral_finset_mem_lem_2 {𝔏 : Type} [aux_sym_7861 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : aux_sym_6440 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : AuxNs3783 y δ R) (aux_sym_7331 : AuxNs3783 z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (aux_sym_4249.AuxNs278.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, h_step_7364⟩ := aux_sym_4249.AuxNs3783.aux_eq_lem_10484 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨aux_sym_5944, h_step_26268⟩ := aux_sym_4249.AuxNs3783.aux_eq_lem_10484 hδ aux_sym_7331 (le_refl ⌊R / δ⌋₊)
  have h_step_55675 : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (aux_sym_4249.AuxNs278.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (aux_sym_4249.AuxNs3783.aux_lem_3057 hδ my aux_sym_7331 c)
  rw [h_step_55675]
  refine aux_sym_4249.integral_sum_eq_of_finset_lem_2 hδ (fun i : ℤ => χ (aux_sym_4249.AuxNs278.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have aux_sym_10234 : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← h_step_26268]
      exact aux_sym_5944.anti (by omega)
    have h1 : aux_sym_4249.AuxNs278.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := aux_sym_4249.AuxNs278.aux_le_lem_2601 hY aux_sym_5944.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [h_step_7364, aux_sym_10234, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [aux_sym_4249.AuxNs278.aux_eq_lem_10877 aux_sym_5944 hi, hbot]

theorem integral_log_le_lem_3 {𝔏 : Type} [aux_sym_7861 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : aux_sym_6440 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (h_step_50717 : δ ≤ R)
    (my : AuxNs3783 y δ R) (aux_sym_7331 : AuxNs3783 z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr h_step_50717
  obtain ⟨q, hq, hqb⟩ := aux_sym_4249.log_le_lem_560 hx
  obtain ⟨hY, h_step_7364⟩ := aux_sym_4249.AuxNs3783.aux_eq_lem_10484 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨aux_sym_5944, h_step_26268⟩ := aux_sym_4249.AuxNs3783.aux_eq_lem_10484 hδ aux_sym_7331 (le_refl ⌊R / δ⌋₊)
  have h_step_7688 := aux_sym_4249.AuxNs278.sum_le_lem_271 hY aux_sym_5944 hq (h_step_7364.trans h_step_26268.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at h_step_7688
  beta_reduce at h_step_7688
  rw [integral_finset_mem_lem_3 χ hbot htop hδ my, integral_finset_mem_lem_3 χ hbot htop hδ aux_sym_7331,
    integral_finset_mem_lem_2 χ hbot htop hδ my aux_sym_7331]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have h_step_7159 : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left h_step_7688 hδ.le
  have h5 := mul_le_mul_of_nonneg_left h_step_7159 he
  nlinarith [h4, h5]

end aux_sym_9833.Field
