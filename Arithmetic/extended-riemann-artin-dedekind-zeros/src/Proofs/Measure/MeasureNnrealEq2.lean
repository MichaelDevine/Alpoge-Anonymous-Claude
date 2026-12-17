module

public import Proofs.Measure.MeasureZmodNnrealDefs
public import Proofs.Measure.MeasureDistSqrtLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs3689
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

variable {w : AuxNs1686}

theorem eq_of_nnreal_lem_406 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : AuxStruct302 w Δ) (C : aux_sym_1797 → Γ) (Z : aux_sym_1797 → Δ)
    (h_step_48370 : AuxNs2909 (aux_sym_352 C Z)) (ρ : ℝ≥0) :
    aux_decl_921 Z (y.Y Z ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C) = y.Y Z := by
  obtain ⟨hC, aux_sym_5944, h_step_5979⟩ := aux_sym_3104.1 h_step_48370
  exact AuxNs204.AuxNs243.eq_of_nnreal_lem_279 w.A aux_sym_5944.1 hC.1 h_step_5979.symm (y.mean Z aux_sym_5944) (y.fix Z aux_sym_5944) ρ

end aux_sym_10207.AuxNs3689
