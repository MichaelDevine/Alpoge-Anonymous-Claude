module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

theorem polynomial_rings_eq_lem_7412 : IsPolynomialRingsEqPred1600 := by
  intro h_mem_hyp_1406 matrix_linear_eq_lem_5150 IsPolyCoeffNatDegLePred6 ι _ _ V
  obtain ⟨T, p₁, hT⟩ := matrix_linear_eq_lem_5150 ι V.dependent V.eqn V.Δ
  obtain ⟨C, p₂, hC⟩ := IsPolyCoeffNatDegLePred6 ι V.dependent V.eqn
  refine ⟨T, C + T * V.Δ.totalDegree, max p₁ p₂, fun p _ hp K _ _ f hf => ?_⟩
  have hmem := hT p (lt_of_le_of_lt (le_max_left _ _) hp) K f (h_mem_hyp_1406 ι V K f hf)
  obtain ⟨c, h_step_hyp_47460, hc⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) K _ hmem
  refine ⟨c, fun i => ?_, hc⟩
  have h1 : (map (Int.castRingHom K) V.Δ ^ T * f).totalDegree ≤
      T * V.Δ.totalDegree + f.totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_mono (support_map_subset _ _)
  have := h_step_hyp_47460 i
  omega

end Arithmetic2.AbelianHeights
