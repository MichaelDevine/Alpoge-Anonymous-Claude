module

public import Proofs.Measure.MeasureIntegralGalois2
public import Proofs.Measure.MeasureNumberFieldNnrealEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_10397 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h η : ℝ} (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α m : ℕ) :
    expNnrealFinsetDef_2 (slice D Θ (auxDef_8707 (n := k) f h η r h β i) α) h η m =
      expNnrealFinsetDef_2 (slice D Θ (auxDef_8707 (n := k) f 1 η r 1 β i) α) 1 η m := by
  have e : slice D Θ (auxDef_8707 (n := k) f h η r h β i) α =
      fun j μ => slice D Θ (auxDef_8707 (n := k) f 1 η r 1 β i) α j (μ / h) := by
    funext j μ
    simp only [slice, aux_eq_lem_16140 f hh η r β i j μ]
  rw [e, eq_of_nnreal_lem_157 _ hh]

end aux_sym_10207.AuxNs214
