module
public import Proofs.ArtinGalois.WittSubspaceNs60MatrixLinearEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs610MatrixLinearMem

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
open Polynomial Corollaries.CombinatoricsGraphNs610.CoreArithmeticNs3862

theorem coeff_exists_lem_20 : CoreArithmeticNs3862 := by
  intro k _ _ n P H _ hP h_mem_hyp_3346 hH h_le_hyp_12056 h_le_hyp_10888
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
  set G := coeffNatDegSumDef_10 φ H with h_step_hyp_17858
  have h_ne_zero_hyp_1506 : G ≠ 0 := fun h => hφ (by rw [← coeff_eq_lem_64, ← h_step_hyp_17858, h]; simp)
  have h_supp_le_hyp_2 : G.natDegree ≤ H.natDegree := coeff_nat_deg_le_lem_60 φ H
  have h_cont_hyp_150 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (coeff_nat_deg_le_lem_14 φ H i).trans (h_le_hyp_10888 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h h_ne_zero_hyp_1506
    omega
  have key := Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430.nat_deg_eq_zero_lem_14 (2 * n) P G hP hdvd (core_arithmetic_prop_of_coeff_nat_deg_lem_2 h_mem_hyp_3346.1 h_mem_hyp_3346.2)
    (core_arithmetic_prop_of_coeff_nat_deg_lem_2 (by have := h_mem_hyp_3346.1; omega) h_cont_hyp_150)
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro z ⟨matrix_linear_eq_lem_13028, hz2⟩
    refine ⟨matrix_linear_eq_lem_13028, ?_⟩
    simp only [h_step_hyp_17858, core_arithmetic_eq_of_coeff_nat_deg_lem φ H h_le_hyp_10888, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
