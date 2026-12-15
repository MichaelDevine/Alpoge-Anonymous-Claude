import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

theorem zmod_eq_of_lin_indep_lem_2 (hFE : IsLinearRecurrenceLtPred6) {k F : Type} [Field k] [Field F] [Algebra k F] [hK : MatrixLinearNs232 k F] :
    Nonempty (Frame k F) := by
  obtain ⟨x, hx, -⟩ := hK.prime_spectrum_abs_mem_lem
  have hnc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hFE k F x hnc
  exact ⟨⟨x, D, hD⟩⟩

theorem SchemesCurvesNs8.polynomial_rings_eq_lem_1690 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place k F) (n : ℤ) :
    SchemesCurvesNs8.deg_ne_lem (Finsupp.single P n : SchemesCurvesNs8 k F) = n := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_single_index rfl

theorem core_arithmetic_eq_lem_20612 : IsArtinGaloisEqPred1124 := by
  intro h_eq_hyp_1778 h_ne_zero_hyp_1494 hDN h_step_hyp_57816 h_finrank_le_hyp_28 hI h_eq_hyp_594 IsConvexMeasureExistsPred82 hM hFE hIP
  have h_step_hyp_1820 : FinrankStruct84 := by
    intro k F _ _ _ _ E hE
    obtain ⟨Φ⟩ := zmod_eq_of_lin_indep_lem_2 hFE (k := k) (F := F)
    have h := h_eq_hyp_1778 k F Φ E
    have h_mem_hyp_370 : (Φ.K - E).deg_ne_lem < 0 := by
      rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, h_ne_zero_hyp_1494 k F Φ]; omega
    rw [hDN k F _ h_mem_hyp_370, finrank_bot] at h
    push_cast at h
    omega
  refine ⟨h_step_hyp_1820, ?_, ?_⟩
  · intro k F _ _ _ _ E P hE
    have h1 := h_step_hyp_1820 k F E (by omega)
    have h2 := h_step_hyp_1820 k F (E - Finsupp.single P 1) (by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.polynomial_rings_eq_lem_1690]; omega)
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.polynomial_rings_eq_lem_1690] at h2
    omega
  · intro k F _ _ _ _ E hE
    have := hIP k F
    obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
    set A : SchemesCurvesNs8 k F := E - (E.deg_ne_lem + 1) • Finsupp.single P 1 with hA
    have h_mem_hyp_2284 : A.deg_ne_lem = -1 := by
      rw [hA, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.polynomial_rings_eq_lem_1690]; ring
    have h_step_hyp_7626 : A ≤ E := by
      intro Q
      rw [hA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have : 0 ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      nlinarith
    have h := h_finrank_le_hyp_28 k F A E h_step_hyp_7626
    rw [hDN k F A (by omega), finrank_bot, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, h_mem_hyp_2284] at h
    push_cast at h
    omega

end Arithmetic2.CoreArithmeticNs3662
