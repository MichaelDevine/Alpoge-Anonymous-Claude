module

public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial

private theorem mvpoly_poly_ne_zero_of_euclid_ncard_lem {T : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hT : T.encard ≤ n) : ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ n ∧
      ∀ z ∈ T, eval (fun i => z i) P = 0 := by
  have hfin : T.Finite := Set.finite_of_encard_le_coe hT
  refine ⟨∏ z ∈ hfin.toFinset, (X 0 - C (z 0)), ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro z _ h
    have := congrArg (eval fun _ => z 0 + 1) h
    simp at this
  · calc _ ≤ ∑ z ∈ hfin.toFinset, (X 0 - C (z 0) : MvPolynomial (Fin 2) ℝ).totalDegree :=
          totalDegree_finsetProd _ _
      _ ≤ ∑ _z ∈ hfin.toFinset, 1 :=
          Finset.sum_le_sum fun z _ => (totalDegree_sub _ _).trans (by simp)
      _ ≤ n := by
        rw [hfin.encard_eq_coe_toFinset_card] at hT
        simpa using hT
  · intro z hz
    rw [map_prod]
    exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hz) (by simp)

private theorem mvpoly_poly_ne_zero_of_euclid_lem {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : IsEuclidEuclidExistsPred Γ) : ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
      ∀ z ∈ Γ, eval (fun i => z i) Q = 0 := by
  rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine ⟨C a * X 0 + C b * X 1 - C c, fun h => ?_, ?_, fun z hz => ?_⟩
    · have h₀ := congrArg (eval ![0, 0]) h
      have h₁ := congrArg (eval ![1, 0]) h
      have h₂ := congrArg (eval ![0, 1]) h
      simp at h₀ h₁ h₂
      rcases hab with ha | hb
      · exact ha (by linarith)
      · exact hb (by linarith)
    · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_))
        (by simp))
      · exact (totalDegree_mul _ _).trans (by simp)
      · exact (totalDegree_mul _ _).trans (by simp)
    · have hz : a * z 0 + b * z 1 = c := hz
      simp [hz]
  · refine ⟨(X 0 - C (c 0)) ^ 2 + (X 1 - C (c 1)) ^ 2 - C (r ^ 2), fun h => ?_, ?_, fun z hz => ?_⟩
    · exact hr.ne' (by simpa using congrArg (eval fun i => c i) h)
    · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_))
        ((totalDegree_C _).le.trans (by norm_num)))
      · exact (totalDegree_pow _ _).trans (by simpa using (totalDegree_sub _ _).trans (by simp))
      · exact (totalDegree_pow _ _).trans (by simpa using (totalDegree_sub _ _).trans (by simp))
    · rw [Metric.mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
        sq_abs, sq_abs] at hz
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2)
      rw [hz] at this
      simp [this]

theorem abs_eq_lem_712 : IsAbelianHeightsEqPred200 := by
  intro G G' hG h_card_hyp_132 g S p hp
  rcases h_card_hyp_132 g S p hp with ⟨Γ, hΓ, hoff⟩ | hS
  · obtain ⟨Q, hQ, h_step_hyp_24324, h_step_hyp_37976⟩ := mvpoly_poly_ne_zero_of_euclid_lem hΓ
    obtain ⟨P, hP, hPdeg, h_step_hyp_23500⟩ := mvpoly_poly_ne_zero_of_euclid_ncard_lem (n := 4) hoff
    have h₆ : 6 ≤ G' g := hG.le ((hG.1.core_arithmetic_le_lem_2840 g).trans' (by norm_num)) (by norm_num)
    refine ⟨Q * P, mul_ne_zero hQ hP, (totalDegree_mul _ _).trans (by omega), fun z hz => ?_⟩
    by_cases h_mem_hyp_1094 : z ∈ Γ
    · simp [h_step_hyp_37976 z h_mem_hyp_1094]
    · simp [h_step_hyp_23500 z ⟨hz, h_mem_hyp_1094⟩]
  · obtain ⟨P, hP, hPdeg, h_step_hyp_36616⟩ := mvpoly_poly_ne_zero_of_euclid_ncard_lem hS
    exact ⟨P, hP, hPdeg.trans (hG.le (i := 1) le_rfl (by norm_num)), h_step_hyp_36616⟩

end Corollaries.AbelianHeightsNs156
