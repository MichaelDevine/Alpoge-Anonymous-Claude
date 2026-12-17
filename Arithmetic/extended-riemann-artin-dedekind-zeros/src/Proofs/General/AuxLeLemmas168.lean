module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistLogLe2
public import Proofs.Measure.MeasureIntegralEventually2
public import Proofs.Topology.EventuallyFilterDistDefs3

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem aux_le_lem_10439 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R D o : ℝ} (h : AuxNs243 y R D o)
    (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) : aux_sym_2804 (y.Y X) ≤ R + o := by
  obtain ⟨u, hu, hd⟩ := h X hX
  have h1 : aux_sym_2804 u ≤ R := AuxNs6519.aux_le_lem_1753 w.A.mass (AuxNs57.IsRat.aux_le_lem_620 hu) hu.range
  have h2 := aux_sym_7357.AuxNs4868.dist_le_lem_198 (y.Y X) u
  rw [dist_comm] at h2
  linarith

end aux_sym_10207.AuxNs200.AuxNs5531
