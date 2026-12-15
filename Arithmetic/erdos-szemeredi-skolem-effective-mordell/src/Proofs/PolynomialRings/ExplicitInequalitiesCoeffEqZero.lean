module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeightedPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem coeff_eq_zero_lem_188 : IsWittSubspaceEqPred858 := by
  intro h_eq_hyp_8094 𝒞 p _ k _ x g w P hI hP hg coeff_ne_zero_of_val_lem hw
  by_contra! witt_subspace_eq_zero_lem_174
  have hpos : ∀ y, 0 < 𝒞.wt y → (x (.inr y)).coeff 0 = 0 :=
    h_eq_hyp_8094 𝒞 k (fun l => (x l).coeff 0) (fun G hG => coeff_eq_zero_of_mvpoly_poly_lem_14 (hI G hG)) witt_subspace_eq_zero_lem_174
  rw [P.as_sum, map_sum] at coeff_ne_zero_of_val_lem
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  rw [ev, aeval_monomial] at hsne
  have zmodDef_48 : ∀ v ∈ s.support, (x v.1.1).coeff v.1.2 ≠ 0 := fun v core_arithmetic_eq_lem_15176 h0 => hsne <| by
    rw [Finsupp.prod, Finset.prod_eq_zero core_arithmetic_eq_lem_15176 (by rw [h0, zero_pow (Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176)]),
      mul_zero]
  have h_step_hyp_44462 : ∀ v ∈ s.support, 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2 = p * v.1.2 := by
    intro v core_arithmetic_eq_lem_15176
    rcases witt_subspace_exists_lem_136 v with ⟨m | y, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (witt_subspace_eq_zero_lem_174 m) (zmodDef_48 _ core_arithmetic_eq_lem_15176)
    · have hy : 𝒞.wt y = 0 := by
        by_contra h
        exact zmodDef_48 _ core_arithmetic_eq_lem_15176 (hpos y (Nat.pos_of_ne_zero h))
      simp [IsWittSubspaceLtPred, Cone.mvpolyPolyIdealDef, hy]
    · simp [IsMvpolyPolyWeightedHomogEqPred2, Cone.mvpolyPolyIdealDef]
  have hw' : w = p * Finsupp.weight (fun v : ConvexMeasureNs106 𝒞.depth => v.1.2) s := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [smul_eq_mul, smul_eq_mul, h_step_hyp_44462 v core_arithmetic_eq_lem_15176, mul_left_comm]
  have hle := (le_weightedTotalDegree _ hs).trans hg
  rcases hw with hdvd | hlt
  · exact hdvd ⟨_, hw'⟩
  · rw [hw'] at hlt
    exact absurd hlt (not_lt.mpr (Nat.mul_le_mul_left p hle))

end Arithmetic2.AbelianHeights.ExplicitInequalities
