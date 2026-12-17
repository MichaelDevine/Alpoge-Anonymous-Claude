import Proofs.NumberField.NumberFieldPolyFinrank11

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem mem_of_complex_lem {i : Fin s}
    (hi : β i = (aux_sym_10675 β : ℂ)) : i ∈ dominantIndices_2 β := by
  have hρ : 0 ≤ aux_sym_10675 β := NNReal.coe_nonneg _
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem complex_ne_lem_6 (hinj : Function.Injective β)
    (hq : auxDef_11405 β) {i₀ i : Fin s} (hi₀ : β i₀ = (aux_sym_10675 β : ℂ))
    (hi : i ∈ dominantIndices_2 β) (aux_sym_8036 : i ≠ i₀) : starRingEnd ℂ (β i) ≠ β i := by
  intro h
  have hρ : (aux_sym_10675 β : ℂ) ≠ 0 := hi₀ ▸ hq.1 i₀
  have hnorm : ‖β i‖ = aux_sym_10675 β := (Finset.mem_filter.1 hi).2
  have h_step_22640 : 0 ≤ aux_sym_10675 β := hnorm ▸ norm_nonneg _
  have aux_sym_6739 : (β i).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hx : β i = ((β i).re : ℂ) := Complex.ext (by simp) (by simp [aux_sym_6739])
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases (abs_eq h_step_22640).1 hnorm with h1 | h1
  · exact aux_sym_8036 (hinj (by rw [hx, hi₀, h1]))
  · refine hq.2 i i₀ aux_sym_8036 2 two_pos ?_
    rw [hx, hi₀, h1, Complex.ofReal_neg, neg_div, div_self hρ]
    norm_num

theorem le_of_poly_complex_lem_4 (hinj : Function.Injective β)
    (hq : auxDef_11405 β)
    (aux_sym_446 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (aux_sym_10675 β : ℂ))
    (h_step_3290 : (Q i₀).natDegree = dominantDegree_2 β Q) (hj : j ∈ dominantIndices_2 β)
    (aux_sym_1391 : β j ≠ (aux_sym_10675 β : ℂ)) (h_step_53498 : (Q j).natDegree = dominantDegree_2 β Q) :
    3 * dominantDegree_2 β Q + 3 ≤ dominantCount_2 β Q ∧
      Even (dominantCount_2 β Q - (dominantDegree_2 β Q + 1)) := by
  classical
  choose g hg using aux_sym_446
  set T := (dominantIndices_2 β).erase i₀
  have aux_sym_8921 : ∀ i, (Q (g i)).natDegree = (Q i).natDegree := fun i => by
    rw [(hg i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _
  have hgg : ∀ i, g (g i) = i := fun i => hinj (by rw [(hg _).1, (hg i).1]; simp)
  have hmem : ∀ i ∈ T, g i ∈ T := by
    intro i hi
    obtain ⟨aux_sym_8036, aux_sym_8526⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨fun h => aux_sym_8036 (hinj ?_), ?_⟩
    · have h1 : starRingEnd ℂ (β i) = β i₀ := by rw [← (hg i).1, h]
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
      rw [h2, hi₀]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(hg i).1, Complex.norm_conj]
      exact (Finset.mem_filter.1 aux_sym_8526).2
  have hfix : ∀ i ∈ T, g i ≠ i := by
    intro i hi h
    obtain ⟨aux_sym_8036, aux_sym_8526⟩ := Finset.mem_erase.1 hi
    exact complex_ne_lem_6 hinj hq hi₀ aux_sym_8526 aux_sym_8036 (by rw [← (hg i).1, h])
  have h_step_28766 : i₀ ∈ dominantIndices_2 β := mem_of_complex_lem hi₀
  have hsplit : dominantCount_2 β Q = ((Q i₀).natDegree + 1) + ∑ i ∈ T, ((Q i).natDegree + 1) :=
    (Finset.add_sum_erase _ _ h_step_28766).symm
  have h_step_23378 : j ∈ T := Finset.mem_erase.2 ⟨fun h => aux_sym_1391 (h ▸ hi₀), hj⟩
  have h_step_16059 : 2 * (dominantDegree_2 β Q + 1) ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := by
    have hsub : ({j, g j} : Finset (Fin s)) ⊆ T := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h_step_23378
      · rw [Finset.mem_singleton.1 hi]; exact hmem j h_step_23378
    calc 2 * (dominantDegree_2 β Q + 1)
        = ∑ i ∈ ({j, g j} : Finset (Fin s)), ((Q i).natDegree + 1) := by
          rw [Finset.sum_pair (hfix j h_step_23378).symm, aux_sym_8921, h_step_53498]; ring
      _ ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset hsub
  have heven : Even (∑ i ∈ T, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i hi _ => hfix i hi)
      (fun i hi => hmem i hi) (fun i _ => hgg i)
    rw [aux_sym_8921]
    exact CharTwo.add_self_eq_zero _
  rw [hsplit, h_step_3290]
  refine ⟨by omega, ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem aux_lem_12931 : auxDef_5099 := by
  intro hcan aux_sym_5102 h_step_16059 k H a u hrec r hr s β Q aux_sym_4336 hs hst h_step_42921
  obtain ⟨-, hq, aux_sym_446⟩ := hcan k H a u hrec r hr s β Q aux_sym_4336
  obtain ⟨i₀, hi₀, h_step_3290⟩ := aux_sym_5102 k H a u hrec r hr s β Q aux_sym_4336 hs h_step_42921
  obtain ⟨he, j, hj, aux_sym_1391, h_step_53498⟩ := h_step_16059 k H a u hrec r hr s β Q aux_sym_4336 hs hst h_step_42921
  obtain ⟨aux_sym_1561, t, ht⟩ :=
    le_of_poly_complex_lem_4 aux_sym_4336.1 hq aux_sym_446 hi₀ h_step_3290 hj aux_sym_1391 h_step_53498
  omega

end aux_sym_5167.AuxNs191.AuxNs80
