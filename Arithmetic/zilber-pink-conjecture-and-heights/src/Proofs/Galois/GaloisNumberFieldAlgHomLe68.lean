module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.NumberField.NumberFieldPolyMatrix35
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Galois.GaloisNumberFieldFinsetLe2
public import Proofs.Galois.GaloisNumberFieldMatrixEq16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249
namespace GaloisNumberFieldNs70
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem log_sum_le_lem : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k),
    -∑ v, h.aux_decl_136 (E.z v) - c * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * (E.aux_sym_5734 + 1)) ≤ h.auxDef_6549 (E.aux_decl_973 (2 * E.aux_sym_5734)) := by
  obtain ⟨aux_sym_9065, aux_sym_10160, hnorm⟩ := GaloisNumberFieldNs35.number_field_matrix_le_lem_2 h
  set K0 : ℝ := 2 * Real.log aux_sym_9065 + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have h_step_40596 : 0 ≤ Real.log aux_sym_9065 := Real.log_nonneg aux_sym_10160
  have h_step_41001 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_step_5574 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have h_step_3171 : 0 ≤ K0 := by rw [hK0]; linarith
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg h_step_3171 aux_sym_7560.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.aux_sym_5734 + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.aux_sym_5734 + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have h_step_54353 : 0 ≤ X := le_trans aux_sym_7560.le hX2
  obtain ⟨h_step_20551, h_step_20177⟩ := GaloisNumberFieldNs109.sum_le_lem_270 h E
  have h_step_39894 : E.aux_decl_973 (2 * E.aux_sym_5734) = (AuxNs6798.lam E.z E.R).aux_sym_254 (toF (matrixDef_292 E.aux_sym_9587 E.R (2 * E.aux_sym_5734))) :=
    eq_of_matrix_det_lem_82 (algebraMap (𝓞 L) L) E.toAuxStruct29 E.aux_sym_9587 (fun v => E.cast v) E.one (2 * E.aux_sym_5734)
  have h_step_6378 : ∀ i j, NumberField.house ((matrixDef_292 E.aux_sym_9587 E.R (2 * E.aux_sym_5734) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734 - 1) :=
    fun i j => number_field_le_of_matrix_lem E.aux_sym_9587 (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.aux_sym_5734) i j
  have hN1 : (1 : ℝ) ≤ aux_sym_9065 * (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734 - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734 - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.log_card_le_of_matrix_lem_3 h.toExt (AuxNs6798.lam E.z E.R) h_step_20551 (matrixDef_292 E.aux_sym_9587 E.R (2 * E.aux_sym_5734)) hN1
    (hnorm (matrixDef_292 E.aux_sym_9587 E.R (2 * E.aux_sym_5734)) _ h_step_6378)
  have hcard : Fintype.card (AuxNs6798.AuxNs5479 E.R) = 2 * E.aux_sym_5734 := AuxNs6798.card_sum_eq_lem_5 _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [h_step_39894]
  have h_step_33088 : Real.log (aux_sym_9065 * (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734 - 1)) ≤ Real.log aux_sym_9065 + 2 * (E.aux_sym_5734 : ℝ) * X := by
    have h_step_1207 : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ h_step_1207.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log h_step_1207 (by nlinarith)
    have h_step_17229 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.aux_sym_5734 - 1 : ℕ) : ℝ) ≤ 2 * (E.aux_sym_5734 : ℝ) := by
      have : 2 * E.aux_sym_5734 - 1 ≤ 2 * E.aux_sym_5734 := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.aux_sym_5734 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have aux_sym_6613 : aux_sym_9945 (2 * E.aux_sym_5734 + 2 * (2 * E.aux_sym_5734)) ≤ 6 * (E.aux_sym_5734 : ℝ) * (Real.log 12 + X) := by
    unfold aux_sym_9945
    have he : ((2 * E.aux_sym_5734 + 2 * (2 * E.aux_sym_5734) : ℕ) : ℝ) = 6 * (E.aux_sym_5734 : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.aux_sym_5734 : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have aux_sym_5369 : 2 * (E.aux_sym_5734 : ℝ) * Real.log (aux_sym_9065 * (2 * (E.H : ℝ)) ^ (2 * E.aux_sym_5734 - 1)) ≤
      2 * (E.aux_sym_5734 : ℝ) * (Real.log aux_sym_9065 + 2 * (E.aux_sym_5734 : ℝ) * X) :=
    mul_le_mul_of_nonneg_left h_step_33088 (by positivity)
  have aux_sym_10335 : (E.aux_sym_5734 : ℝ) ≤ (E.aux_sym_5734 : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast h0
      nlinarith
  have aux_sym_4995 : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ aux_sym_7560.ne'] at this
  have aux_sym_10825 : (E.aux_sym_5734 : ℝ) * K0 ≤ (E.aux_sym_5734 : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right aux_sym_10335 h_step_3171) (mul_le_mul_of_nonneg_left aux_sym_4995 (by positivity))
  have G2 : (E.aux_sym_5734 : ℝ) * X ≤ (E.aux_sym_5734 : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right aux_sym_10335 h_step_54353
  have aux_sym_8878 : (E.aux_sym_5734 : ℝ) * Real.log 12 * 18 + (E.aux_sym_5734 : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.aux_sym_5734 : ℝ) * Real.log aux_sym_9065 * 2 = (E.aux_sym_5734 : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [aux_sym_5369, aux_sym_6613, aux_sym_10825, G2, aux_sym_8878, h_step_20177, hcomap]

end GaloisNumberFieldNs70
end aux_sym_9833.Field
