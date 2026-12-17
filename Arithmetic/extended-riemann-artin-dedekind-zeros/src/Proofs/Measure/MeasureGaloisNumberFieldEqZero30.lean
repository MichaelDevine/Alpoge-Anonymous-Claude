module

public import Proofs.Measure.MeasureGaloisNumberFieldLe263
public import Proofs.Measure.MeasureGaloisNumberFieldEq73
public import Proofs.Measure.MeasureGaloisNumberFieldLe235

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq_zero_lem_3 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      dist F.aux_sym_2528 F.x' ≤ E.g.β * (E.Z ^ k)⁻¹ ∧ E.S.aux_sym_10069 F.aux_sym_2528 = 0 :=
  MeasureGaloisNs27.dist_eq_zero_lem_10 hH

end aux_sym_10207.AuxNs3964

end
