module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberFieldLe335

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3891.AuxNs2142

open aux_sym_4249 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_521 (p : aux_sym_360 L) : ℝ≥0 := (((p.1.P : ℕ) ^ (ringHomDef_152 p - 1) : ℕ) : ℝ≥0)

theorem aux_eq_lem_7003 (p : aux_sym_360 L) : (aux_sym_521 p : ℝ) = aux_sym_11017 p := by
  simp [aux_sym_521, aux_sym_11017, aux_sym_1974]

theorem aux_sym_1787 (p : aux_sym_360 L) : 1 ≤ aux_sym_11017 p := (MeasureGaloisNs21.ring_hom_log_le_lem p).1

theorem aux_lem_20007 {L' : Type} [aux_sym_7861 L'] {x x' : aux_sym_6440 L'} (h : aux_sym_6440.aux_sym_9799 x x') (t : ℝ≥0) :
    aux_sym_6440.aux_sym_9799 (t • x) (t • x') := by
  unfold aux_sym_6440.aux_sym_9799 at *
  rw [← aux_sym_7451, h, aux_sym_10020.eq_zero_of_nnreal_lem]

theorem aux_sym_5039 {L' : Type} [aux_sym_7861 L'] {x x' z : aux_sym_6440 L'} (h : aux_sym_6440.AuxNs5301 x x' z) (t : ℝ≥0) :
    aux_sym_6440.AuxNs5301 (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold aux_sym_6440.AuxNs6352 at *
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, h', mul_zero]

theorem aux_le_lem_10585 {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) : a ≤ B := by
  nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3891.AuxNs2142
