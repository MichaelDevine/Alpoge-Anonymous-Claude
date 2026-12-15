module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Complex MatrixLinearNs1572

private def euclidDef_8 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

private theorem tensor_liouville_prop_lem_60 {Γ : Set ℂ} (h : CoreArithmeticNs3112 Γ) :
    IsEuclidEuclidExistsPred (euclidDef_8 ⁻¹' Γ) := by
  rcases h with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine Or.inl ⟨a, b, c, hab, ?_⟩
    ext p
    simp [euclidAbsDef, absDef_524, euclidDef_8]
  · refine Or.inr ⟨euclidDef_8.symm c, r, hr, ?_⟩
    ext p
    rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← euclidDef_8.dist_map,
      euclidDef_8.apply_symm_apply]

private theorem tensor_liouville_prop_of_euclid_lem {b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)}
    (h : TensorLiouvilleNs52 b (euclidDef_8 '' T) (euclidDef_8 ∘ p)) : TensorLiouvilleNs52 b T p := by
  intro z hz i
  obtain ⟨t, ht, hd⟩ := h _ (Set.mem_image_of_mem _ hz) i
  exact ⟨t, ht, by rwa [Function.comp_apply, euclidDef_8.dist_map] at hd⟩

private theorem tensor_liouville_prop_lem_68 {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) {s : Set E} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ F
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (collinear_iff_of_mem hp₀).1 hs
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)).2 ⟨f v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := core_arithmetic_eq_lem_15176 p hp
  exact ⟨r, by simp⟩

private theorem tensor_liouville_not_of_euclid_lem {g : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)} (h : IsEuclidPropPred g S p) :
    IsNormExistsPred32 (euclidDef_8 '' S) ∧
      CombinatoricsGraphNs176 g (euclidDef_8 '' S) (euclidDef_8 ∘ p) ∧
      ¬ Collinear ℝ {(euclidDef_8 ∘ p) 0, (euclidDef_8 ∘ p) 1, (euclidDef_8 ∘ p) 2} := by
  obtain ⟨hRS, ⟨hinj, hmem, hdist⟩, hcol⟩ := h
  refine ⟨?_, ⟨euclidDef_8.injective.comp hinj, fun i ↦ Set.mem_image_of_mem _ (hmem i),
    fun i j ↦ ?_⟩, fun hc ↦ hcol ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hRS z hz w hw
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  · obtain ⟨t, ht, hd⟩ := hdist i j
    exact ⟨t, ht, by rw [Function.comp_apply, Function.comp_apply, euclidDef_8.dist_map, hd]⟩
  · have := tensor_liouville_prop_lem_68 euclidDef_8.symm.toLinearEquiv.toLinearMap hc
    simpa [Set.image_insert_eq] using this

theorem tensor_liouville_eq_lem_444 : IsAbelianHeightsEqPred656 := by
  intro G
  constructor
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := tensor_liouville_not_of_euclid_lem h
    rcases hC g _ _ hR hB hcol with hN | ⟨Γ, hΓ, ⟨e, he⟩, hN⟩
    · exact Or.inl (tensor_liouville_prop_of_euclid_lem hN)
    · refine Or.inr ⟨_, tensor_liouville_prop_lem_60 hΓ, ⟨e, fun k ↦ he k⟩, tensor_liouville_prop_of_euclid_lem ?_⟩
      intro z hz i
      refine hN z ?_ i
      obtain ⟨w, ⟨hw, h_step_hyp_41476⟩, rfl⟩ := hz
      exact ⟨Set.mem_image_of_mem _ hw, h_step_hyp_41476⟩
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := tensor_liouville_not_of_euclid_lem h
    rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard⟩ | hN
    · refine Or.inl ⟨_, tensor_liouville_prop_lem_60 hΓ, ?_⟩
      rw [← euclidDef_8.injective.injOn.encard_image]
      refine le_trans (Set.encard_le_encard ?_) hcard
      rintro _ ⟨w, ⟨hw, h_step_hyp_41476⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, h_step_hyp_41476⟩
    · exact Or.inr (tensor_liouville_prop_of_euclid_lem hN)

theorem tensor_liouville_eq_lem_784 : IsAbelianHeightsEqPred932 := by
  intro G hC g S p h
  obtain ⟨hR, hB, hcol⟩ := tensor_liouville_not_of_euclid_lem h
  rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard, hN⟩ | hN
  · have hsub : euclidDef_8 '' (S \ euclidDef_8 ⁻¹' Γ) ⊆ euclidDef_8 '' S \ Γ := by
      rintro _ ⟨w, ⟨hw, h_step_hyp_41476⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, h_step_hyp_41476⟩
    refine Or.inl ⟨_, tensor_liouville_prop_lem_60 hΓ, ?_, tensor_liouville_prop_of_euclid_lem fun z hz i =>
      hN z (hsub hz) i⟩
    rw [← euclidDef_8.injective.injOn.encard_image]
    exact le_trans (Set.encard_le_encard hsub) hcard
  · exact Or.inr (tensor_liouville_prop_of_euclid_lem hN)

end Corollaries.AbelianHeightsNs156
