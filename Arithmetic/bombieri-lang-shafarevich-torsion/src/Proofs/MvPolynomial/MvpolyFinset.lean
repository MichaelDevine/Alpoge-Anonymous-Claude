module
public import Proofs.MvPolynomial.MvpolyIdealPrime3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

theorem aux_lem_33351 : auxDef_13450 := by
  intro h_step_17180 aux_sym_4200 aux_sym_8921 ι _ _ V
  obtain ⟨T, p₁, hT⟩ := aux_sym_4200 ι V.dependent V.eqn V.Δ
  obtain ⟨C, p₂, hC⟩ := aux_sym_8921 ι V.dependent V.eqn
  refine ⟨T, C + T * V.Δ.totalDegree, max p₁ p₂, fun p _ hp K _ _ f hf => ?_⟩
  have hmem := hT p (lt_of_le_of_lt (le_max_left _ _) hp) K f (h_step_17180 ι V K f hf)
  obtain ⟨c, h_step_41959, hc⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) K _ hmem
  refine ⟨c, fun i => ?_, hc⟩
  have h1 : (map (Int.castRingHom K) V.Δ ^ T * f).totalDegree ≤
      T * V.Δ.totalDegree + f.totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_mono (support_map_subset _ _)
  have := h_step_41959 i
  omega

end aux_sym_5167.aux_sym_6953
