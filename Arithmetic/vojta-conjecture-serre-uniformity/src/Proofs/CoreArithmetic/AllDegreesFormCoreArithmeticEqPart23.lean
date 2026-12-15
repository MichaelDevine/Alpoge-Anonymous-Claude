import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362
import Proofs.MatrixLinear.DFieldDetInjExists

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

theorem core_arithmetic_eq_lem_22262 : MatrixLogPrimeStruct2 := by
  intro F _ _ m n A l hl hA
  classical
  set B := A.map (algebraMap (𝓞 F) F) with hB
  obtain ⟨a, c, ha, diff_det_eq_of_matrix_lem_6⟩ := Arithmetic2.D.MatrixLinearFieldNs.det_inj_exists_of_matrix_lem B
  set δ : 𝓞 F := (A.submatrix a c).det with hδ
  have h_deriv_hyp_24 : ((δ : 𝓞 F) : F) = (B.submatrix a c).det := RingHom.map_det _ _
  have prop_fld_1244 : δ ≠ 0 := by
    intro h0
    apply diff_det_eq_of_matrix_lem_6
    rw [← h_deriv_hyp_24, h0]
    rfl
  refine ⟨δ, prop_fld_1244, ?_, ?_⟩
  ·
    have hk : B.rank ≤ m := by
      simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := ((m + n + 1 : ℕ) : ℝ) * Real.exp l with hY
    have h_le_hyp_11368 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
      (Real.one_le_exp hl)
    have h_step_hyp_1538 : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l := by
      intro i j
      have h1 := Real.exp_le_exp.2 (hA (a i) (c j))
      rw [logHeightFinrankDef_2, Real.exp_log (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    have hfac : ((B.rank.factorial : ℕ) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank := by
      exact_mod_cast (Nat.factorial_le_pow B.rank).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house ((δ : 𝓞 F) : F) ≤ Y ^ (m + n) := by
      calc house ((δ : 𝓞 F) : F)
            ≤ (Fintype.card (Fin B.rank)).factorial * Real.exp l ^ Fintype.card (Fin B.rank) :=
            det_le_of_matrix_lem_10 _ _ (Real.exp_pos l).le h_step_hyp_1538
        _ = (B.rank.factorial : ℝ) * Real.exp l ^ B.rank := by rw [Fintype.card_fin]
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank * Real.exp l ^ B.rank :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = Y ^ B.rank := by rw [hY, mul_pow]
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ h_le_hyp_11368 (by omega)
    calc logHeightFinrankDef_2 δ ≤ Real.log (Y ^ (m + n)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_le_hyp_11368) hh)
      _ = (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, hY, Real.log_mul (by positivity) (Real.exp_pos l).ne', Real.log_exp]
          push_cast
          ring
  ·
    intro K _ φ h_step_hyp_50470
    have h_matrix_det_ne_zero_hyp_2 : ((A.map φ).submatrix a c).det ≠ 0 := by
      have : (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) := rfl
      rw [this, ← RingHom.map_det]
      exact h_step_hyp_50470
    calc B.rank = Fintype.card (Fin B.rank) := (Fintype.card_fin _).symm
      _ ≤ (A.map φ).rank := Arithmetic2.D.MatrixLinearFieldNs.card_le_of_matrix_det_lem_2 _ a c h_matrix_det_ne_zero_hyp_2

end Arithmetic2.AllDegreesForm
