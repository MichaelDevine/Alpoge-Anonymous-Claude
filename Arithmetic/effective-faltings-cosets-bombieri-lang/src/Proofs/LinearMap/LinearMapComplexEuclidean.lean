module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Complex AuxNs3904

private def linearMapComplexEuclideanDef_2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

private theorem of_complex_lem_208 {Γ : Set ℂ} (h : AuxNs5338 Γ) :
    euclideanDistDef_2 (linearMapComplexEuclideanDef_2 ⁻¹' Γ) := by
  rcases h with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine Or.inl ⟨a, b, c, hab, ?_⟩
    ext p
    simp [euclideanDef_2, aux_sym_9995, linearMapComplexEuclideanDef_2]
  · refine Or.inr ⟨linearMapComplexEuclideanDef_2.symm c, r, hr, ?_⟩
    ext p
    rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← linearMapComplexEuclideanDef_2.dist_map,
      linearMapComplexEuclideanDef_2.apply_symm_apply]

private theorem aux_sym_7678 {b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)}
    (h : AuxNs1615 b (linearMapComplexEuclideanDef_2 '' T) (linearMapComplexEuclideanDef_2 ∘ p)) : AuxNs1615 b T p := by
  intro z hz i
  obtain ⟨t, ht, hd⟩ := h _ (Set.mem_image_of_mem _ hz) i
  exact ⟨t, ht, by rwa [Function.comp_apply, linearMapComplexEuclideanDef_2.dist_map] at hd⟩

private theorem of_linear_map_lem_8 {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) {s : Set E} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ F
  obtain ⟨v, aux_sym_6589⟩ := (collinear_iff_of_mem hp₀).1 hs
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)).2 ⟨f v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := aux_sym_6589 p hp
  exact ⟨r, by simp⟩

private theorem of_euclidean_lem_2 {g : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)} (h : euclideanDef_5 g S p) :
    complexNormDef_10 (linearMapComplexEuclideanDef_2 '' S) ∧
      AuxNs1289 g (linearMapComplexEuclideanDef_2 '' S) (linearMapComplexEuclideanDef_2 ∘ p) ∧
      ¬ Collinear ℝ {(linearMapComplexEuclideanDef_2 ∘ p) 0, (linearMapComplexEuclideanDef_2 ∘ p) 1, (linearMapComplexEuclideanDef_2 ∘ p) 2} := by
  obtain ⟨hRS, ⟨hinj, hmem, hdist⟩, hcol⟩ := h
  refine ⟨?_, ⟨linearMapComplexEuclideanDef_2.injective.comp hinj, fun i ↦ Set.mem_image_of_mem _ (hmem i),
    fun i j ↦ ?_⟩, fun hc ↦ hcol ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hRS z hz w hw
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  · obtain ⟨t, ht, hd⟩ := hdist i j
    exact ⟨t, ht, by rw [Function.comp_apply, Function.comp_apply, linearMapComplexEuclideanDef_2.dist_map, hd]⟩
  · have := of_linear_map_lem_8 linearMapComplexEuclideanDef_2.symm.toLinearEquiv.toLinearMap hc
    simpa [Set.image_insert_eq] using this

theorem aux_lem_15435 : auxDef_7752 := by
  intro G
  constructor
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := of_euclidean_lem_2 h
    rcases hC g _ _ hR hB hcol with hN | ⟨Γ, hΓ, ⟨e, he⟩, hN⟩
    · exact Or.inl (aux_sym_7678 hN)
    · refine Or.inr ⟨_, of_complex_lem_208 hΓ, ⟨e, fun k ↦ he k⟩, aux_sym_7678 ?_⟩
      intro z hz i
      refine hN z ?_ i
      obtain ⟨w, ⟨hw, h_step_36608⟩, rfl⟩ := hz
      exact ⟨Set.mem_image_of_mem _ hw, h_step_36608⟩
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := of_euclidean_lem_2 h
    rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard⟩ | hN
    · refine Or.inl ⟨_, of_complex_lem_208 hΓ, ?_⟩
      rw [← linearMapComplexEuclideanDef_2.injective.injOn.encard_image]
      refine le_trans (Set.encard_le_encard ?_) hcard
      rintro _ ⟨w, ⟨hw, h_step_36608⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, h_step_36608⟩
    · exact Or.inr (aux_sym_7678 hN)

theorem aux_lem_26720 : auxDef_11338 := by
  intro G hC g S p h
  obtain ⟨hR, hB, hcol⟩ := of_euclidean_lem_2 h
  rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard, hN⟩ | hN
  · have hsub : linearMapComplexEuclideanDef_2 '' (S \ linearMapComplexEuclideanDef_2 ⁻¹' Γ) ⊆ linearMapComplexEuclideanDef_2 '' S \ Γ := by
      rintro _ ⟨w, ⟨hw, h_step_36608⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, h_step_36608⟩
    refine Or.inl ⟨_, of_complex_lem_208 hΓ, ?_, aux_sym_7678 fun z hz i =>
      hN z (hsub hz) i⟩
    rw [← linearMapComplexEuclideanDef_2.injective.injOn.encard_image]
    exact le_trans (Set.encard_le_encard hsub) hcard
  · exact Or.inr (aux_sym_7678 hN)

end AuxNs3019.AuxNs1893
