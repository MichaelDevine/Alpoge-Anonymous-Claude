module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.General.NnrealLe2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs5984

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ]

theorem aux_le_lem_6835 {y : AuxStruct302 w Γ} {R D o : ℝ} (hR : 0 ≤ R) (ho : 0 ≤ o) (h : AuxNs243 y R D o) :
    aux_sym_1607 y ≤ R + o := by
  classical
  by_cases hX : ∃ X : aux_sym_1797 → Γ, AuxNs2909 X
  · obtain ⟨X, h_step_45997⟩ := hX
    obtain ⟨y', hy', hd⟩ := h X h_step_45997
    have hn : aux_sym_2804 y' ≤ R := aux_le_lem_7262 w hR hy'
    have ht : aux_sym_2804 (y.Y X) ≤ dist (y.Y X) y' + aux_sym_2804 y' := dist_triangle _ _ _
    rw [aux_eq_lem_14495 y X h_step_45997]
    rw [dist_comm] at hd
    linarith
  · have h0 : aux_sym_1607 y = 0 := by
      unfold aux_sym_1607
      exact dite_eq_right_iff.mpr fun h' => absurd h' hX
    rw [h0]
    linarith

end aux_sym_10207.AuxNs259.AuxNs5984
