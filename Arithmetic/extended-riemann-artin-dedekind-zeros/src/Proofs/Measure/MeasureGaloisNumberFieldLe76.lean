module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberFieldEq96
public import Proofs.Measure.MeasureGaloisNumberFieldLe233
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9659 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * aux_sym_2804 F.aux_sym_7479 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.aux_sym_7479 (E.auxDef_4623 (finsetDef_124 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := AuxNs4248.aux_eq_zero_lem_268 (L := L)
  obtain ⟨c₂, h₂⟩ := AuxNs4248.aux_le_lem_5735 hH κ k
  refine ⟨max c₁ c₂, fun E hE F hM => ?_⟩
  have hm := h₁ E (hE.mono (le_max_left _ _)) F
  have hi := h₂ E (hE.mono (le_max_right _ _)) F hM
  have key := (E.S.aux_sym_195.dist_eq_zero_lem_4 F.aux_sym_7479 (E.A • finsetDef_124 F)).1
  rw [AuxNs2764.AuxNs5206.GaloisNumberFieldNs45.aux_eq_lem_1889 E.w.toExt hm, eq_of_nnreal_lem_359] at key
  exact hi.trans key

end aux_sym_10207.AuxNs3964.AuxNs3204

end
