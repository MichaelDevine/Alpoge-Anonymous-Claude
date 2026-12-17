import Proofs.NumberField.NumberFieldMvpolyFinrank110

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs36

open MvPolynomial

namespace AuxNs1113

theorem ne_zero_of_lin_indep_lem_10 {F : Type} [Field F] {z y g : Fin 3 → F} (hg : g ≠ 0) (h_step_5611 : g ⬝ᵥ z = 0)
    (hgy : g ⬝ᵥ y = 0) (hzy : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  have hw : crossProduct z y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hzy
  have h_step_9400 : crossProduct g (crossProduct z y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hgy, dotProduct_comm z g, h_step_5611, zero_smul, zero_smul, sub_zero]
  have h_step_32633 : ¬ LinearIndependent F ![g, crossProduct z y] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact h_step_9400
  rw [LinearIndependent.pair_iff' hg] at h_step_32633
  push Not at h_step_32633
  obtain ⟨c, hc⟩ := h_step_32633
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by rw [← hc, zero_smul])

theorem mvpoly_eval_ne_zero_of_finset_lem_2 {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : mvpolyFinsetAevalDef_11 Λ G) (hz : z ≠ 0) (h_step_21571 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have hP : (algebraMap F (AlgebraicClosure F) ∘ z) ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congr_fun h i
    simpa using this
  have hPG : aeval (algebraMap F (AlgebraicClosure F) ∘ z) G = 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr h_step_21571
  obtain ⟨c, hc, -⟩ := hG _ hP hPG
  intro h
  apply hc
  rw [aeval_algebraMap_apply]
  exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr (congr_fun h c)

theorem mvpoly_eval_eq_zero_lem_5 {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous N) (h_step_21571 : eval z G = 0) : (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  have h := congr_arg (eval z) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, h_step_21571, smul_zero] at h
  rw [dotProduct, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem mvpoly_eval_eq_zero_lem_7 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z y : Fin 3 → F}
    (hy : AuxNs410 (fun _ : Unit => G) z y) : (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct, ← hy ()]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end AuxNs1113

theorem aux_lem_4585 : AuxNs1113 := by
  intro N F _ Λ G z y hG hsmooth h_step_21571 hy hzy
  have hz : z ≠ 0 := by simpa using hzy.ne_zero 0
  exact AuxNs1113.ne_zero_of_lin_indep_lem_10 (AuxNs1113.mvpoly_eval_ne_zero_of_finset_lem_2 hsmooth hz h_step_21571)
    (AuxNs1113.mvpoly_eval_eq_zero_lem_5 hG h_step_21571) (AuxNs1113.mvpoly_eval_eq_zero_lem_7 hy) hzy

end aux_sym_5167.AuxNs409.AuxNs36
