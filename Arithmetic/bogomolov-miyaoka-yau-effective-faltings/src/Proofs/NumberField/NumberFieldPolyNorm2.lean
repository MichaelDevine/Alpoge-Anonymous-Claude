import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial

theorem aux_lem_14554 : auxDef_12815 := by
  intro hS hD d ε hε
  obtain ⟨B, hB⟩ := hD d ε hε
  refine ⟨max B 0, fun f hm aux_sym_8921 hdisc α hα β hβ => ?_⟩
  have h1 := (hB f aux_sym_8921 hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  have h_step_51003 : 1 ≤ aux_sym_6549 f.discr := (hS.1 f.discr).1
  have h_step_8318 : aux_sym_6549 f.discr ≤ |(f.discr : ℝ)| := (hS.1 f.discr).2.1 hdisc
  have h_step_16006 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have aux_sym_4200 : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  have aux_sym_9763 : aux_sym_6549 f.discr ≤ aux_sym_8815 f := by
    unfold aux_sym_8815
    apply le_min h_step_8318
    have := Real.one_le_rpow h_step_16006 aux_sym_4200
    nlinarith
  have hdb : 0 < aux_sym_8815 f := lt_of_lt_of_le (by linarith) aux_sym_9763
  calc ‖α - β‖ ≤ B * aux_sym_8815 f * aux_sym_6549 f.discr ^ ε := h1
    _ ≤ max B 0 * aux_sym_8815 f * aux_sym_6549 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ max B 0 * aux_sym_8815 f * aux_sym_8815 f ^ ε := by
        gcongr
    _ = max B 0 * aux_sym_8815 f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end aux_sym_5167.aux_sym_7962.aux_sym_279
