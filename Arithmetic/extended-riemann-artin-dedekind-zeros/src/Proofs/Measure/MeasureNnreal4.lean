module
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureNnrealNs5

open aux_sym_9833 aux_sym_4249 aux_sym_10020 aux_sym_10207.AuxNs207

theorem aux_lem_6665 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R R' o : ℝ} (h : AuxNs5581 y R o)
    (hR : R ≤ R') : AuxNs5581 y R' o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd⟩

end aux_sym_10207.AuxNs200.MeasureNnrealNs5
