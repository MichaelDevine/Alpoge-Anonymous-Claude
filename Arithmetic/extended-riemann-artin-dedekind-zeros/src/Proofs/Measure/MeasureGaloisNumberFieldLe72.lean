module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEq18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs548
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_card_le_lem_3 (E : AuxNs3964 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328 ≤ E.Z ^ 2 := by
  have hD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    rw [aux_sym_10207.AuxNs205.MeasureGaloisNs193.alg_hom_card_eq_lem_4 E.w]
    have h5 := E.aux_sym_10850
    have h1 : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) < ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast h1
    linarith [E.pow_le]
  have hK : (E.aux_sym_7328 : ℝ) ≤ E.Z := by
    have h2 := E.fld_1473
    have : E.aux_sym_7328 ≤ E.g.K := by
      rw [E.aux_sym_8422]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by exact_mod_cast this) E.aux_sym_8480
  have h_step_1054 : 0 ≤ E.Z := by linarith [E.aux_sym_5516]
  calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328 ≤ E.Z * E.Z := mul_le_mul hD hK (Nat.cast_nonneg _) h_step_1054
    _ = E.Z ^ 2 := by ring

end aux_sym_10207.AuxNs3964.AuxNs548

end

