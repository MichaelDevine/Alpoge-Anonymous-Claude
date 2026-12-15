import Proofs.CoreArithmetic.PositivityInjNeZero

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem core_arithmetic_mem_lem_40 {i : Fin s}
    (hi : β i = (dominantModulus β : ℂ)) : i ∈ dominantIndices β := by
  have hρ : 0 ≤ dominantModulus β := NNReal.coe_nonneg _
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem core_arithmetic_ne_of_inj_lem (hinj : Function.Injective β)
    (hq : IsWittSubspaceNeZeroPred44 β) {i₀ i : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (hi : i ∈ dominantIndices β) (coeff_ne_zero_of_val_lem : i ≠ i₀) : starRingEnd ℂ (β i) ≠ β i := by
  intro h
  have hρ : (dominantModulus β : ℂ) ≠ 0 := hi₀ ▸ hq.1 i₀
  have hnorm : ‖β i‖ = dominantModulus β := (Finset.mem_filter.1 hi).2
  have h_lt_hyp_894 : 0 ≤ dominantModulus β := hnorm ▸ norm_nonneg _
  have core_arithmetic_eq_of_has_deriv_lem : (β i).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hx : β i = ((β i).re : ℂ) := Complex.ext (by simp) (by simp [core_arithmetic_eq_of_has_deriv_lem])
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases (abs_eq h_lt_hyp_894).1 hnorm with h1 | h1
  · exact coeff_ne_zero_of_val_lem (hinj (by rw [hx, hi₀, h1]))
  · refine hq.2 i i₀ coeff_ne_zero_of_val_lem 2 two_pos ?_
    rw [hx, hi₀, h1, Complex.ofReal_neg, neg_div, div_self hρ]
    norm_num

theorem core_arithmetic_le_of_inj_nat_deg_lem (hinj : Function.Injective β)
    (hq : IsWittSubspaceNeZeroPred44 β)
    (polynomial_rings_eq_lem_148 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (h_le_hyp_922 : (Q i₀).natDegree = dominantDegree β Q) (hj : j ∈ dominantIndices β)
    (prop_fld_236 : β j ≠ (dominantModulus β : ℂ)) (h_step_hyp_60444 : (Q j).natDegree = dominantDegree β Q) :
    3 * dominantDegree β Q + 3 ≤ dominantCount β Q ∧
      Even (dominantCount β Q - (dominantDegree β Q + 1)) := by
  classical
  choose g hg using polynomial_rings_eq_lem_148
  set T := (dominantIndices β).erase i₀
  have IsPolyCoeffNatDegLePred6 : ∀ i, (Q (g i)).natDegree = (Q i).natDegree := fun i => by
    rw [(hg i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _
  have hgg : ∀ i, g (g i) = i := fun i => hinj (by rw [(hg _).1, (hg i).1]; simp)
  have hmem : ∀ i ∈ T, g i ∈ T := by
    intro i hi
    obtain ⟨coeff_ne_zero_of_val_lem, coreArithmeticDef_2274⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨fun h => coeff_ne_zero_of_val_lem (hinj ?_), ?_⟩
    · have h1 : starRingEnd ℂ (β i) = β i₀ := by rw [← (hg i).1, h]
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
      rw [h2, hi₀]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(hg i).1, Complex.norm_conj]
      exact (Finset.mem_filter.1 coreArithmeticDef_2274).2
  have hfix : ∀ i ∈ T, g i ≠ i := by
    intro i hi h
    obtain ⟨coeff_ne_zero_of_val_lem, coreArithmeticDef_2274⟩ := Finset.mem_erase.1 hi
    exact core_arithmetic_ne_of_inj_lem hinj hq hi₀ coreArithmeticDef_2274 coeff_ne_zero_of_val_lem (by rw [← (hg i).1, h])
  have h_mem_hyp_2204 : i₀ ∈ dominantIndices β := core_arithmetic_mem_lem_40 hi₀
  have hsplit : dominantCount β Q = ((Q i₀).natDegree + 1) + ∑ i ∈ T, ((Q i).natDegree + 1) :=
    (Finset.add_sum_erase _ _ h_mem_hyp_2204).symm
  have h_step_hyp_26426 : j ∈ T := Finset.mem_erase.2 ⟨fun h => prop_fld_236 (h ▸ hi₀), hj⟩
  have h_step_hyp_18170 : 2 * (dominantDegree β Q + 1) ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := by
    have hsub : ({j, g j} : Finset (Fin s)) ⊆ T := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h_step_hyp_26426
      · rw [Finset.mem_singleton.1 hi]; exact hmem j h_step_hyp_26426
    calc 2 * (dominantDegree β Q + 1)
        = ∑ i ∈ ({j, g j} : Finset (Fin s)), ((Q i).natDegree + 1) := by
          rw [Finset.sum_pair (hfix j h_step_hyp_26426).symm, IsPolyCoeffNatDegLePred6, h_step_hyp_60444]; ring
      _ ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset hsub
  have heven : Even (∑ i ∈ T, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i hi _ => hfix i hi)
      (fun i hi => hmem i hi) (fun i _ => hgg i)
    rw [IsPolyCoeffNatDegLePred6]
    exact CharTwo.add_self_eq_zero _
  rw [hsplit, h_le_hyp_922]
  refine ⟨by omega, ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem core_arithmetic_eq_lem_10006 : IsCoreArithmeticEqPred1068 := by
  intro hcan witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_18170 k H a u hrec r hr s β Q sumDef_264 hs hst h_diff_hyp_84
  obtain ⟨-, hq, polynomial_rings_eq_lem_148⟩ := hcan k H a u hrec r hr s β Q sumDef_264
  obtain ⟨i₀, hi₀, h_le_hyp_922⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 k H a u hrec r hr s β Q sumDef_264 hs h_diff_hyp_84
  obtain ⟨he, j, hj, prop_fld_236, h_step_hyp_60444⟩ := h_step_hyp_18170 k H a u hrec r hr s β Q sumDef_264 hs hst h_diff_hyp_84
  obtain ⟨IsSumExistsPred28, t, ht⟩ :=
    core_arithmetic_le_of_inj_nat_deg_lem sumDef_264.1 hq polynomial_rings_eq_lem_148 hi₀ h_le_hyp_922 hj prop_fld_236 h_step_hyp_60444
  omega

end Arithmetic2.Roth.Positivity
