module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureMatrixDetLe11
public import Proofs.Measure.MeasureIntegrableIntegralLe81
public import Proofs.Measure.MeasureGaloisNumberField287
public import Proofs.Measure.MeasureIntegrableIntegralLe35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_9833.Field
namespace GaloisNumberFieldNs98

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_injective_lem_112 (k : ℕ) : Function.Injective fun v : Fin k => ((aux_sym_1256.AuxNs284.aux_sym_118 k v : ℤ) : L) := by
  intro a b h
  simp only [aux_sym_1256.AuxNs284.aux_sym_118, Int.cast_neg, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def numberFieldMatrixDef (w : AuxNs1686 L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.AuxNs1526 (z v))
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R) : w.AuxNs4061 k where
  toAuxStruct29 := aux_sym_1256.AuxNs284.auxDef_7061 (aux_injective_lem_112 k) z R hz
  aux_sym_9587 v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [aux_sym_1256.AuxNs284.auxDef_7061, aux_sym_9362, toF]
  one v := by simp [Matrix.det_fin_two]
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    have aux_sym_6589 : ((v : ℕ) : ℝ) ≤ k := by exact_mod_cast v.2.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using aux_sym_6589)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')

theorem sum_eq_lem_103 (w : AuxNs1686 L) {k : ℕ} (E : w.AuxNs4061 k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.AuxNs1526 (E.aux_sym_347 ((Q : L), 1)) ∧ aux_sym_10033.AuxNs2652 (E.aux_sym_347 ((Q : L), 1)) E.aux_sym_5734 ∧
      (E.aux_sym_347 ((Q : L), 1)).aux_sym_181 = ∑ v, (E.z v).aux_sym_181 := by
  have hoff : E.aux_sym_10349 ((Q : L), 1) := MeasureIntegrableNs47.aux_lem_30265 w.toAuxStruct6 E hg hQ
  have hp0 : ((Q : L), (1 : L)) ≠ 0 := hoff.1
  refine ⟨AuxNs6195.aux_lem_29929 w.toAuxStruct6 E hoff, ?_, ?_⟩
  · rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ hoff]; exact aux_sym_10033.AuxStruct29.aux_lem_3719 _ hp0
  · rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ hoff]; exact aux_sym_10033.AuxStruct29.sum_eq_lem_765 _ hp0

theorem log_le_lem_159 (w : AuxNs1686 L) {k : ℕ} (E : w.AuxNs4061 k) {R Q : ℕ} {z : w.W.M.F} {l B' : ℝ} (aux_sym_6640 : 1 ≤ k)
    (h_step_8187 : 1 ≤ Q) (h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.aux_decl_136 (E.z v) = w.aux_decl_136 z)
    (h_step_11302 : w.aux_decl_136 z ≤ l * B') (h_step_1735 : 0 ≤ l * B') (hc0 : 0 ≤ w.aux_sym_9065) :
    w.logSumDef_4 w.aux_sym_9065 E (Q + k) ≤ w.aux_sym_9065 / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_step_8187
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_step_50216 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg h_step_53081
  have h_step_4010 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  unfold AuxStruct6.logSumDef_4
  rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h_step_10213, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have h_step_10441 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have h_step_11388 : Real.log 2 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := Real.log_le_log (by norm_num) h_step_10441
  have h_step_46413 : 0 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := le_trans (Real.log_nonneg (by norm_num)) h_step_11388
  have h_step_17065 : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have h_step_46073 : 0 ≤ Real.log ((Q + k : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have aux_sym_8385 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    have h1 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤ ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) := by
      have : (k : ℝ) * R + 1 ≤ ((k : ℝ) * R + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this h_step_46073
    have h2 : ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h_step_50299 : (k : ℝ) * w.aux_decl_136 z ≤ k * (l * B') := mul_le_mul_of_nonneg_left h_step_11302 (by positivity)
  have h_step_42029 : 0 ≤ (k : ℝ) * (l * B') := mul_nonneg (by positivity) h_step_1735
  have h_step_33655 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    positivity
  have aux_sym_7472 : (k : ℝ) * w.aux_decl_136 z + ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) +
      ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) := by
    have h3 : ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hK2 : 0 ≤ w.aux_sym_9065 * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.aux_sym_9065 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.aux_decl_136 z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.aux_sym_9065 * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left aux_sym_7472 hK2
    _ = _ := by ring

end GaloisNumberFieldNs98
end aux_sym_9833.Field.AuxNs305
