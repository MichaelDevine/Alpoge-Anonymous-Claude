import Proofs.NumberField.NumberFieldMvpolyRingHom2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 MvPolynomial NumberField aux_sym_349

private lemma aux_le_lem_5538 {x t J L : ℝ} (aux_sym_5952 : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem aux_lem_865 : numberFieldLogDef_30 := by
  intro F _ _ ι s J z u τ U V aux_sym_5952 hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change aux_sym_2211 (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change aux_sym_2211 (U j) ≤ 1 / 4 * (2 * J)
      exact aux_le_lem_5538 aux_sym_5952 hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change aux_sym_2211 (V j) ≤ 1 / 4 * (2 * J)
      exact aux_le_lem_5538 aux_sym_5952 hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
