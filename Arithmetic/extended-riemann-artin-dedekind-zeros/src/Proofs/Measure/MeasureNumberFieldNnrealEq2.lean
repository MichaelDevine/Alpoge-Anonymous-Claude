module

public import Proofs.Measure.MeasureIntegralGalois2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_eq_lem_1332 (P : aux_sym_2427) {h : ℝ} (hh : 0 < h) (η : ℝ) (j : ℕ) (μ : ℝ) :
    aux_sym_2427.aux_sym_3831 P h η j μ = aux_sym_2427.aux_sym_3831 P 1 η j (μ / h) := by
  unfold aux_sym_2427.aux_sym_3831
  rw [div_one]
  by_cases hμ : 0 < μ
  · simp only [hμ, div_pos hμ hh, ↓reduceIte]
  · have hμ' : ¬ 0 < μ / h := fun h' => hμ (by
      have := mul_pos h' hh
      rwa [div_mul_cancel₀ _ hh.ne'] at this)
    simp only [hμ, hμ', ↓reduceIte]

theorem aux_eq_lem_16140 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h : ℝ} (hh : 0 < h) (η : ℝ) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    auxDef_8707 (n := k) f h η r h β i j μ = auxDef_8707 (n := k) f 1 η r 1 β i j (μ / h) := by
  have e : 2 * (μ / h) / (3 * 1) = 2 * μ / (3 * h) := by
    field_simp
  simp only [auxDef_8707, nnrealDef_140, aux_sym_9270, nnrealSumDef_2, Finset.sum_apply, aux_eq_lem_1332 _ hh, e]

theorem eq_of_nnreal_lem_157 (t : ℕ → ℝ → ℝ≥0) {h : ℝ} (hh : 0 < h) (η : ℝ) (m : ℕ) :
    expNnrealFinsetDef_2 (fun j μ => t j (μ / h)) h η m = expNnrealFinsetDef_2 t 1 η m := by
  classical
  funext k'
  unfold expNnrealFinsetDef_2
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro H ν h1 h2
    have := H (h * ν) (by rw [one_mul] at h1; exact mul_lt_mul_of_pos_left h1 hh)
      (by rw [one_mul] at h2; exact mul_le_mul_of_nonneg_left h2 hh.le)
    dsimp only at this
    rwa [mul_div_cancel_left₀ _ hh.ne'] at this
  · intro H μ h1 h2
    apply H
    · rw [one_mul, lt_div_iff₀ hh, mul_comm]; exact h1
    · rw [one_mul, div_le_iff₀ hh, mul_comm]; exact h2

end aux_sym_10207.AuxNs214
