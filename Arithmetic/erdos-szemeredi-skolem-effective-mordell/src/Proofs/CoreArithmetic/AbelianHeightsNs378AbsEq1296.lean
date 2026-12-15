module
public import Proofs.TensorLiouville.AbelianHeightsNs378NcardExistsPred30

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

open Complex

theorem abs_eq_lem_1296 : IsTensorLiouvilleEqPred40 := by
  intro N B h_ne_zero_hyp_538 h_step_hyp_23234 S hRS hN
  obtain ⟨T, hTS, val_fld_1524, hl | ⟨c, r, hc⟩⟩ := h_ne_zero_hyp_538 S hRS (lt_of_le_of_lt (by norm_cast; omega) hN)
  · exact ⟨T, hTS, Or.inl ⟨hl, val_fld_1524⟩⟩
  have hB : (B : ℕ∞) < T.encard := by
    by_contra! h_step_hyp_44922
    have : S.encard ≤ ((N + B + 4 : ℕ) : ℕ∞) := by
      calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
        _ ≤ 4 + B := add_le_add val_fld_1524 h_step_hyp_44922
        _ ≤ _ := by norm_cast; omega
    exact (lt_of_lt_of_le hN this).false
  let e := orthonormalBasisOneI.repr.symm
  have hR : IsNormExistsPred32 (e '' S) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := hRS p hp q hq
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  have hcos : EuclideanGeometry.Cospherical (e '' T) := by
    refine ⟨e c, r, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [e.dist_map]
    exact hc p hp
  obtain ⟨T', -, h_step_hyp_15052, c', r', hc'⟩ :=
    h_step_hyp_23234 (e '' S) (e '' T) hR (Set.image_mono hTS) (e.injective.encard_image T ▸ hB) hcos
  refine ⟨S ∩ e ⁻¹' T', Set.inter_subset_left, Or.inr ⟨⟨e.symm c', r', fun p hp ↦ ?_⟩, ?_⟩⟩
  · rw [← e.dist_map, e.apply_symm_apply]
    exact hc' (e p) hp.2
  · rw [Set.sdiff_self_inter, ← e.injective.encard_image, Set.image_sdiff_preimage]
    exact h_step_hyp_15052

end Corollaries.AbelianHeightsNs378
