import Proofs.PolynomialRings.WittSubspaceNs10LogStruct48

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

private lemma polynomial_rings_le_lem_1020 {x t J L : ℝ} (matrix_eq_zero_lem_168 : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem abs_eq_lem_46 : LogStruct48 := by
  intro F _ _ ι s J z u τ U V matrix_eq_zero_lem_168 hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change logHeightFinrankDef_2 (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change logHeightFinrankDef_2 (U j) ≤ 1 / 4 * (2 * J)
      exact polynomial_rings_le_lem_1020 matrix_eq_zero_lem_168 hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change logHeightFinrankDef_2 (V j) ≤ 1 / 4 * (2 * J)
      exact polynomial_rings_le_lem_1020 matrix_eq_zero_lem_168 hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
