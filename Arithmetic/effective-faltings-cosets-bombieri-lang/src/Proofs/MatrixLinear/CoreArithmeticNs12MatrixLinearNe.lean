import Proofs.AbelianHeights.CoreArithmeticNs12ZmodZmod22

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12

open MvPolynomial

namespace MatrixLinearNs386

theorem matrix_linear_ne_zero_of_lin_indep_lem_6 {F : Type} [Field F] {z y g : Fin 3 → F} (hg : g ≠ 0) (h_ne_zero_hyp_186 : g ⬝ᵥ z = 0)
    (hgy : g ⬝ᵥ y = 0) (hzy : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  have hw : crossProduct z y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hzy
  have h_step_hyp_10702 : crossProduct g (crossProduct z y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hgy, dotProduct_comm z g, h_ne_zero_hyp_186, zero_smul, zero_smul, sub_zero]
  have h_lin_indep_not_hyp : ¬ LinearIndependent F ![g, crossProduct z y] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact h_step_hyp_10702
  rw [LinearIndependent.pair_iff' hg] at h_lin_indep_not_hyp
  push Not at h_lin_indep_not_hyp
  obtain ⟨c, hc⟩ := h_lin_indep_not_hyp
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by rw [← hc, zero_smul])

theorem deriv_ne_zero_of_mvpoly_poly_lem_28 {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : IsDerivMvpolyPolyExistsPred Λ G) (hz : z ≠ 0) (h_step_hyp_24340 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have hP : (algebraMap F (AlgebraicClosure F) ∘ z) ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congr_fun h i
    simpa using this
  have hPG : aeval (algebraMap F (AlgebraicClosure F) ∘ z) G = 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr h_step_hyp_24340
  obtain ⟨c, hc, -⟩ := hG _ hP hPG
  intro h
  apply hc
  rw [aeval_algebraMap_apply]
  exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr (congr_fun h c)

theorem deriv_eq_zero_of_mvpoly_poly_lem_48 {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous N) (h_step_hyp_24340 : eval z G = 0) : (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  have h := congr_arg (eval z) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, h_step_hyp_24340, smul_zero] at h
  rw [dotProduct, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem deriv_eq_zero_of_mvpoly_poly_lem_66 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z y : Fin 3 → F}
    (hy : ConvexMeasureConeNs6 (fun _ : Unit => G) z y) : (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct, ← hy ()]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end MatrixLinearNs386

theorem matrix_linear_ne_zero_lem_144 : MatrixLinearNs386 := by
  intro N F _ Λ G z y hG hsmooth h_step_hyp_24340 hy hzy
  have hz : z ≠ 0 := by simpa using hzy.ne_zero 0
  exact MatrixLinearNs386.matrix_linear_ne_zero_of_lin_indep_lem_6 (MatrixLinearNs386.deriv_ne_zero_of_mvpoly_poly_lem_28 hsmooth hz h_step_hyp_24340)
    (MatrixLinearNs386.deriv_eq_zero_of_mvpoly_poly_lem_48 hG h_step_hyp_24340) (MatrixLinearNs386.deriv_eq_zero_of_mvpoly_poly_lem_66 hy) hzy

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12
