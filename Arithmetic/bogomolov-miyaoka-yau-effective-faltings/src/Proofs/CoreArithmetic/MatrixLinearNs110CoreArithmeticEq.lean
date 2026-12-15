import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

theorem core_arithmetic_eq_lem_11234 : IsArtinGaloisEqPred2024 := by
  intro hS hD d ε hε
  obtain ⟨B, hB⟩ := hD d ε hε
  refine ⟨max B 0, fun f hm IsPolyCoeffNatDegLePred6 hdisc α hα β hβ => ?_⟩
  have h1 := (hB f IsPolyCoeffNatDegLePred6 hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  have h_discr_le_hyp_2 : 1 ≤ sum_mem_of_ideal_lem_10 f.discr := (hS.1 f.discr).1
  have h_discr_abs_le_hyp_2 : sum_mem_of_ideal_lem_10 f.discr ≤ |(f.discr : ℝ)| := (hS.1 f.discr).2.1 hdisc
  have h_discr_abs_le_hyp_4 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have matrix_linear_eq_lem_5150 : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  have core_arithmetic_eq_lem_22782 : sum_mem_of_ideal_lem_10 f.discr ≤ discrNatDegAbsDef f := by
    unfold discrNatDegAbsDef
    apply le_min h_discr_abs_le_hyp_2
    have := Real.one_le_rpow h_discr_abs_le_hyp_4 matrix_linear_eq_lem_5150
    nlinarith
  have hdb : 0 < discrNatDegAbsDef f := lt_of_lt_of_le (by linarith) core_arithmetic_eq_lem_22782
  calc ‖α - β‖ ≤ B * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 f.discr ^ ε := h1
    _ ≤ max B 0 * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ max B 0 * discrNatDegAbsDef f * discrNatDegAbsDef f ^ ε := by
        gcongr
    _ = max B 0 * discrNatDegAbsDef f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end Arithmetic2.MilnorWood.MatrixLinearNs110
