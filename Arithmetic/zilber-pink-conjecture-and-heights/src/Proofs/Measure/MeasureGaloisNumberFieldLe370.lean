module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.NumberField.NumberFieldPolyMatrix35
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Galois.GaloisNumberFieldFinsetLe2
public import Proofs.Galois.GaloisNumberFieldMatrixEq16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161
open aux_sym_4249 aux_sym_10020 AuxNs355

namespace MeasureGaloisNs186

theorem log_le_lem_320 (H aux_sym_5734 : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1)) := by
  have h_step_6656 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_47087 : (0 : ℝ) ≤ aux_sym_5734 := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem log_le_lem_178 (H aux_sym_5734 : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1)) := by
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := log_le_lem_320 H aux_sym_5734 hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ aux_sym_7560.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx aux_sym_7560.le)

theorem log_le_lem_580 (H aux_sym_5734 e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * aux_sym_5734) {aux_sym_9065 : ℝ} (aux_sym_10160 : 1 ≤ aux_sym_9065) :
    ((2 * aux_sym_5734 : ℕ) : ℝ) * Real.log (aux_sym_9065 * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log aux_sym_9065 / Real.log 2) * (((aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1))) +
        4 * (((aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1))) := by
  have h_step_6656 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_47087 : (0 : ℝ) ≤ aux_sym_5734 := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1)) with hℓ
  have h_step_6812 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_le_lem_320 H aux_sym_5734 hH)
  have h_step_14708 : 0 ≤ Real.log aux_sym_9065 := Real.log_nonneg aux_sym_10160
  have h_step_23367 := log_le_lem_178 H aux_sym_5734 hH h_step_14708
  rw [← hℓ] at h_step_23367
  have h_step_33088 : Real.log (aux_sym_9065 * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log aux_sym_9065 + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * aux_sym_5734 := by exact_mod_cast he
  have h_step_38482 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_step_32162 : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have aux_sym_1492 : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * aux_sym_5734) * ℓ :=
    mul_le_mul he1 h_step_32162 h_step_38482 (by positivity)
  have aux_sym_4257 := mul_le_mul_of_nonneg_left aux_sym_1492 (by positivity : (0 : ℝ) ≤ 2 * aux_sym_5734)
  have aux_sym_1323 := mul_le_mul_of_nonneg_left h_step_23367 (by positivity : (0 : ℝ) ≤ 2 * aux_sym_5734)
  have h_step_37854 : 0 ≤ Real.log aux_sym_9065 / Real.log 2 := div_nonneg h_step_14708 (Real.log_pos (by norm_num)).le
  have aux_sym_9620 : (aux_sym_5734 : ℝ) * (Real.log aux_sym_9065 / Real.log 2 * ℓ) ≤ ((aux_sym_5734 : ℝ) + 1) ^ 2 * (Real.log aux_sym_9065 / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have aux_sym_4065 : (aux_sym_5734 : ℝ) * aux_sym_5734 * ℓ ≤ ((aux_sym_5734 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_step_6812
  rw [h_step_33088]; push_cast
  linarith only [aux_sym_1323, aux_sym_4257, aux_sym_9620, aux_sym_4065]

theorem aux_le_lem_7763 (H aux_sym_5734 e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (aux_sym_5187 : e ≤ 2 * aux_sym_5734) :
    3 * aux_sym_9945 (e + 2 * (2 * aux_sym_5734)) ≤ 72 * (((aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1))) := by
  have h_step_6656 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_47087 : (0 : ℝ) ≤ aux_sym_5734 := Nat.cast_nonneg _
  have h_step_15985 := log_le_lem_320 H aux_sym_5734 hH
  set ℓ := Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1)) with hℓ
  have h_step_6812 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) h_step_15985
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * aux_sym_5734) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have h_step_46769 : (e : ℝ) + 2 * (2 * aux_sym_5734) ≤ 6 * ((aux_sym_5734 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * aux_sym_5734 := by exact_mod_cast aux_sym_5187
    linarith
  have h_step_21241 : Real.log (8 * (2 * H * ((aux_sym_5734 : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * aux_sym_5734))) ≤ Real.log (8 * (2 * H * ((aux_sym_5734 : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have aux_sym_5417 : Real.log (2 * ((e : ℝ) + 2 * (2 * aux_sym_5734))) ≤ 4 * ℓ := by linarith
  have h_step_46413 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * aux_sym_5734))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * aux_sym_5734)) * Real.log (2 * ((e : ℝ) + 2 * (2 * aux_sym_5734))) ≤
      (6 * ((aux_sym_5734 : ℝ) + 1)) * (4 * ℓ) := mul_le_mul h_step_46769 aux_sym_5417 h_step_46413 (by linarith)
  have hnl : ((aux_sym_5734 : ℝ) + 1) * ℓ ≤ ((aux_sym_5734 : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_step_6812
  simp only [aux_sym_9945]; push_cast
  linarith only [hmul, hnl]

theorem log_le_lem_61 (H aux_sym_5734 e : ℕ) (hH : 1 ≤ H) (aux_sym_5187 : e ≤ 2 * aux_sym_5734) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * aux_sym_5734)) * x ≤
      18 * (x / Real.log 2) * (((aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1))) := by
  have h_step_47087 : (0 : ℝ) ≤ aux_sym_5734 := Nat.cast_nonneg _
  have hxB := log_le_lem_178 H aux_sym_5734 hH hx
  set ℓ := Real.log (2 * H * ((aux_sym_5734 : ℝ) + 1)) with hℓ
  have h_step_6812 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_le_lem_320 H aux_sym_5734 hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have h_step_46769 : (e : ℝ) + 2 * (2 * aux_sym_5734) ≤ 6 * ((aux_sym_5734 : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * aux_sym_5734 := by exact_mod_cast aux_sym_5187
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * aux_sym_5734)) * x ≤ (6 * ((aux_sym_5734 : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul h_step_46769 hxB hx (by linarith)
  have r2 : ((aux_sym_5734 : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((aux_sym_5734 : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end MeasureGaloisNs186

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_le_lem_8396 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.aux_sym_5734 →
    -h.auxDef_6549 (E.aux_decl_973 e) ≤ logSumDef_3 h c E := by
  obtain ⟨aux_sym_9065, aux_sym_10160, hnorm⟩ := GaloisNumberFieldNs35.number_field_matrix_le_lem_2 h
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_41908 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_step_14708 : 0 ≤ Real.log aux_sym_9065 := Real.log_nonneg aux_sym_10160
  have h_step_37854 : 0 ≤ Real.log aux_sym_9065 / Real.log 2 := div_nonneg h_step_14708 aux_sym_7560.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg h_step_41908 aux_sym_7560.le
  refine ⟨2 * (Real.log aux_sym_9065 / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 aux_sym_5187
  obtain ⟨hw, aux_sym_6910⟩ := GaloisNumberFieldNs109.sum_le_lem_270 h E
  have h_step_39894 : E.aux_decl_973 e =
      (AuxNs6798.lam E.z E.R).aux_sym_254 ((matrixDef_292 E.aux_sym_9587 E.R e).map (algebraMap (𝓞 L) L)) :=
    eq_of_matrix_det_lem_82 (algebraMap (𝓞 L) L) E.toAuxStruct29 E.aux_sym_9587 E.cast E.one e
  have h_step_6656 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have aux_sym_5406 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ aux_sym_9065 * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le aux_sym_10160 aux_sym_5406
  have hnt : matrixDef_16 (aux_decl_305 h.b (toF (matrixDef_292 E.aux_sym_9587 E.R e))) (aux_sym_9065 * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => number_field_le_of_matrix_lem E.aux_sym_9587 E.bound E.R e i j)
  have key := Ext.log_card_le_of_matrix_lem_3 h.toExt _ hw (matrixDef_292 E.aux_sym_9587 E.R e) hN hnt
  have hG : h.auxDef_6549 ((AuxNs6798.lam E.z E.R).aux_sym_254 (toF (matrixDef_292 E.aux_sym_9587 E.R e))) = h.auxDef_6549 (E.aux_decl_973 e) := by
    rw [h_step_39894]
  have h_step_803 : Fintype.card (AuxNs6798.AuxNs5479 E.R) = 2 * E.aux_sym_5734 := AuxNs6798.card_sum_eq_lem_5 E.R
  rw [hG, h_step_803, Fintype.card_fin] at key
  have l1 := MeasureGaloisNs186.log_le_lem_580 E.H E.aux_sym_5734 e E.one_le (by omega) aux_sym_10160
  have aux_sym_1247 := MeasureGaloisNs186.aux_le_lem_7763 E.H E.aux_sym_5734 e E.one_le he1 aux_sym_5187
  have aux_sym_2187 := MeasureGaloisNs186.log_le_lem_61 E.H E.aux_sym_5734 e E.one_le aux_sym_5187 h_step_41908
  unfold logSumDef_3
  push_cast at key l1
  linarith only [key, aux_sym_6910, l1, aux_sym_1247, aux_sym_2187]

end aux_sym_9833.Field.AuxNs4978.AuxNs1161
