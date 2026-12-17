module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

theorem measure_integral_eq_of_complex_lem (g : ℍ → ℂ) (s : Set ℍ) :
    aux_sym_6545 g s = ∫⁻ τ in s, ‖g τ‖ₑ ^ 2 ∂(volume.comap UpperHalfPlane.coe) := by
  have hμ : (volume : Measure ℂ).restrict (((↑) : ℍ → ℂ) '' s) =
      ((volume.comap UpperHalfPlane.coe).restrict s).map UpperHalfPlane.coe := by
    rw [← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
      ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.restrict_map,
      Set.preimage_image_eq _ measurableEmbedding_coe.injective]
  rw [aux_sym_6545, hμ, measurableEmbedding_coe.lintegral_map]
  simp only [ofComplex_apply]

private lemma measurable_lem_8 (n : ℤ) : Measurable fun τ : ℍ => T ^ n • τ := by
  rw [← measurableEmbedding_coe.measurable_comp_iff]
  have h : (UpperHalfPlane.coe ∘ fun τ : ℍ => T ^ n • τ) = fun τ : ℍ => (τ : ℂ) + n :=
    funext fun τ => coe_T_zpow_smul_eq τ
  rw [h]
  exact measurable_coe.add_const _

private lemma aux_lem_9274 (n : ℤ) :
    MeasurableEmbedding fun τ : ℍ => T ^ n • τ := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun τ : ℍ => T ^ (-n) • τ)
    (measurable_lem_8 n) ?_ (measurable_lem_8 (-n)) ?_
  · have : Set.range (fun τ : ℍ => T ^ n • τ) = Set.univ :=
      Set.range_eq_univ.2 fun σ => ⟨T ^ (-n) • σ, by simp [smul_smul]⟩
    rw [this]
    exact MeasurableSet.univ
  · intro τ
    simp [smul_smul]

private lemma measure_comap_lem (n : ℤ) :
    MeasurePreserving (fun τ : ℍ => T ^ n • τ) (volume.comap UpperHalfPlane.coe)
      (volume.comap UpperHalfPlane.coe) := by
  refine ⟨measurable_lem_8 n, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_lem_8 n) hA, measurableEmbedding_coe.comap_apply,
    measurableEmbedding_coe.comap_apply]
  have h_step_10179 : ((↑) : ℍ → ℂ) '' ((fun τ : ℍ => T ^ n • τ) ⁻¹' A) =
      (fun z : ℂ => z + n) ⁻¹' (((↑) : ℍ → ℂ) '' A) := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨T ^ n • τ, hτ, coe_T_zpow_smul_eq τ⟩
    · rintro ⟨σ, hσ, hz⟩
      have aux_sym_6739 : 0 < z.im := by
        have := σ.im_pos
        rw [← coe_im, hz] at this
        simpa using this
      refine ⟨⟨z, aux_sym_6739⟩, ?_, rfl⟩
      show T ^ n • (⟨z, aux_sym_6739⟩ : ℍ) ∈ A
      have heq : T ^ n • (⟨z, aux_sym_6739⟩ : ℍ) = σ := by
        apply UpperHalfPlane.ext
        rw [coe_T_zpow_smul_eq, hz]
      rw [heq]
      exact hσ
  rw [h_step_10179, measure_preimage_add_right]

private lemma eq_of_complex_lem_304 (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (τ : ℍ) :
    g (T ^ n • τ) = g τ := by
  induction n using Int.induction_on generalizing τ with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_smul, ih, hg]
  | pred k ih =>
    rw [zpow_sub_one, mul_smul, ih, ← hg (T⁻¹ • τ), smul_inv_smul]

theorem eq_of_complex_lem_351 (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (s : Set ℍ) :
    aux_sym_6545 g ((fun τ => T ^ n • τ) '' s) = aux_sym_6545 g s := by
  rw [measure_integral_eq_of_complex_lem, measure_integral_eq_of_complex_lem,
    ← (measure_comap_lem n).setLIntegral_comp_emb (aux_lem_9274 n)]
  simp only [eq_of_complex_lem_304 g hg n]

end AuxNs3019
