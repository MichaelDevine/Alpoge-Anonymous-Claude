import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace CoreArithmeticNs2680

private theorem core_arithmetic_eq_lem_11662 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : Place k F}
    (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem polynomial_rings_eq_lem_1690 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place k F)
    (n : ℤ) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P n : SchemesCurvesNs8 k F) = n := by
  simp [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index]

end CoreArithmeticNs2680

open CoreArithmeticNs2680 in
theorem core_arithmetic_eq_lem_1700 : FinrankStruct84 → ArtinGaloisStruct294 → IsArtinGaloisEqPred1590 := by
  intro h_le_hyp_1704 convexMeasureDef_844 h_finrank_le_hyp_46 _ hPl _ _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hC hC' h_step_hyp_15928
  have := hC
  have := hC'
  have : Nonempty (Place k F) := by
    have := convexMeasureDef_844 k F
    infer_instance
  obtain P := Classical.arbitrary (Place k F)
  obtain ⟨P', hP', hU⟩ := (hPl k F k' F' hC hC' h_step_hyp_15928).2 P
  set n : ℤ := ((2 * genus k F + 2 * genus k' F' : ℕ) : ℤ) with hn
  have h1 : ∀ (Q : Place k F) (Q' : Place k' F'), Q'.R.comap (algebraMap F F') = Q.R →
      (Finsupp.single P' n : SchemesCurvesNs8 k' F') Q' = (Finsupp.single P n : SchemesCurvesNs8 k F) Q := by
    intro Q Q' hQ
    by_cases hq : P = Q
    · subst hq
      simp [hU Q' hQ]
    · have hq' : P' ≠ Q' := by
        rintro rfl
        exact hq (core_arithmetic_eq_lem_11662 (hP'.symm.trans hQ))
      simp [hq, hq']
  have h2 : ∀ Q' : Place k' F', (∀ Q : Place k F, Q'.R.comap (algebraMap F F') ≠ Q.R) →
      (Finsupp.single P' n : SchemesCurvesNs8 k' F') Q' = 0 := by
    intro Q' hQ
    have hq : P' ≠ Q' := by
      rintro rfl
      exact hQ P hP'
    simp [hq]
  have h_zmod_eq_hyp_14 := h_finrank_le_hyp_46 k F k' F' hC hC' h_step_hyp_15928 _ _ h1 h2
  have hF := h_le_hyp_1704 k F (Finsupp.single P n) (by rw [polynomial_rings_eq_lem_1690]; omega)
  have hF' := h_le_hyp_1704 k' F' (Finsupp.single P' n) (by rw [polynomial_rings_eq_lem_1690]; omega)
  rw [polynomial_rings_eq_lem_1690] at hF hF'
  rw [h_zmod_eq_hyp_14] at hF'
  omega

end Arithmetic2.CoreArithmeticNs3662
