module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly83
public import Proofs.Polynomial.PolyLinearMapFinsetEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895.aux_sym_309
open Polynomial AuxNs3019.AuxNs3895.AuxNs6631

theorem aux_lem_4654 : AuxNs6631 := by
  intro k _ _ n P H _ hP h_step_43576 hH h_step_43303 h_step_38948
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := polyLinearMapFinsetDef_2 φ H with h_step_15761
  have h_step_41509 : G ≠ 0 := fun h => hφ (by rw [← coeff_eq_of_poly_linear_map_lem_2, ← h_step_15761, h]; simp)
  have h_step_53182 : G.natDegree ≤ H.natDegree := poly_le_of_linear_map_lem φ H
  have h_step_32086 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (poly_coeff_le_of_linear_map_lem φ H i).trans (h_step_38948 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h h_step_41509
    omega
  have key := aux_sym_5167.AuxNs6785.AuxStruct209.aux_lem_15848 (2 * n) P G hP hdvd (of_poly_coeff_lem_26 h_step_43576.1 h_step_43576.2)
    (of_poly_coeff_lem_26 (by have := h_step_43576.1; omega) h_step_32086)
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro z ⟨aux_sym_10234, hz2⟩
    refine ⟨aux_sym_10234, ?_⟩
    simp only [h_step_15761, eq_of_poly_linear_map_lem φ H h_step_38948, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end AuxNs3019.AuxNs3895.aux_sym_309
