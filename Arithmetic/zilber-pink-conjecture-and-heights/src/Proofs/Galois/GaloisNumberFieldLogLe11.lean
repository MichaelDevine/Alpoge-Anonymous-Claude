module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Galois.GaloisNumberFieldAlgHomEq22
public import Proofs.Measure.MeasureGaloisNumberField380
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasureMatrixDet34
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureMatrixNnreal2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9454 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_step_54353 : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h_step_22240 : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have h_step_54981 : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right h_step_54981 h_step_22240
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem number_field_le_lem_18 (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((auxDef_653 ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [auxDef_653, h0, h1, ha] <;> linarith

theorem aux_lem_3934 (a a' : ℤ) :
    auxDef_653 ((a : ℤ) : 𝓞 L) 0 0 * auxDef_653 ((a' : ℤ) : 𝓞 L) 0 1 - auxDef_653 ((a : ℤ) : 𝓞 L) 0 1 * auxDef_653 ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [auxDef_653]
  ring

theorem aux_le_lem_10413 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem aux_le_lem_8608 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem log_le_lem_553 {Hn k aux_sym_3464 : ℕ} {T R B aux_sym_4990 : ℝ} (h_step_41758 : (0 : ℝ) < Hn) (h_step_53081 : (0 : ℝ) < k) (h_step_49122 : 0 < aux_sym_4990)
    (h_step_47044 : Real.log Hn ≤ T) (h_step_12507 : (aux_sym_3464 : ℝ) ≤ R) (aux_sym_8385 : (k : ℝ) + T + R + B + 1 ≤ aux_sym_4990) (hB0 : 0 ≤ B)
    (h_step_4423 : (k : ℝ) * aux_sym_3464 ≤ aux_sym_4990) (aux_sym_6640 : (1 : ℝ) ≤ k) (h_step_12408 : 0 ≤ R) :
    Real.log (2 * Hn * k * aux_sym_3464) ≤ aux_sym_4990 ∧ Real.log (2 * Hn * ((k : ℝ) * aux_sym_3464 + 1)) ≤ 2 * aux_sym_4990 := by
  have aux_sym_1247 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * aux_sym_3464) ≤ aux_sym_4990 := by
    rcases Nat.eq_zero_or_pos aux_sym_3464 with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_step_49122.le
    · have h_step_35570 : (1 : ℝ) ≤ aux_sym_3464 := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_step_41758) h_step_53081).ne' (lt_of_lt_of_le one_pos h_step_35570).ne',
        Real.log_mul (mul_pos two_pos         h_step_41758).ne' h_step_53081.ne', Real.log_mul two_ne_zero h_step_41758.ne']
      have aux_sym_3262 := Real.log_le_sub_one_of_pos h_step_53081
      have aux_sym_8942 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_step_35570)
      linarith only [aux_sym_1247, aux_sym_3262, aux_sym_8942, h_step_47044, h_step_12507, aux_sym_8385, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * aux_sym_3464 + 1)) ≤ 2 * aux_sym_4990 := by
    have hp1 : (0 : ℝ) < (k : ℝ) * aux_sym_3464 + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos h_step_41758).ne' hp1.ne', Real.log_mul two_ne_zero h_step_41758.ne']
    have aux_sym_2187 := Real.log_le_sub_one_of_pos hp1
    linarith only [aux_sym_1247, aux_sym_2187, h_step_47044, h_step_4423, aux_sym_8385, aux_sym_6640, h_step_12408, hB0]
  exact ⟨hL, hL2⟩

theorem aux_le_lem_7834 {D c B aux_sym_4990 K Λ k T R : ℝ} (hK : K = 1 / (8 * aux_sym_4990)) (h_step_12027 : 300 ≤ aux_sym_4990) (hΛ : aux_sym_4990 ^ 10 ≤ Λ)
    (h_step_33617 : c ≤ aux_sym_4990) (aux_sym_8385 : k + T + R + B + 1 ≤ aux_sym_4990) (aux_sym_6640 : 1 ≤ k) (h_step_12408 : 0 ≤ R) (aux_sym_4786 : 0 ≤ T) (hS1 : 1 ≤ aux_sym_4990)
    (aux_sym_6639 : aux_sym_4990 ≤ aux_sym_4990 ^ 4) (h_step_12026 : 0 ≤ D) (h_step_8621 : D ≤ aux_sym_4990) (h_step_49122 : 0 < aux_sym_4990) :
    D * (B + 4 * aux_sym_4990 ^ 4 + c * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine aux_le_lem_9454 h_step_12027 hΛ ?_
  have e : c * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4)) = c * (8 * aux_sym_4990 ^ 2) := by ring
  have h_step_21241 : c * (8 * aux_sym_4990 ^ 2) ≤ aux_sym_4990 * (8 * aux_sym_4990 ^ 2) := mul_le_mul_of_nonneg_right h_step_33617 (by positivity)
  have h_step_50044 : B ≤ aux_sym_4990 := by linarith only [aux_sym_8385, aux_sym_6640, h_step_12408, aux_sym_4786]
  have aux_sym_4030 : aux_sym_4990 ^ 3 ≤ aux_sym_4990 ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_7858 : aux_sym_4990 * (8 * aux_sym_4990 ^ 2) = 8 * aux_sym_4990 ^ 3 := by ring
  have aux_sym_7472 : B + 4 * aux_sym_4990 ^ 4 + c * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4)) ≤ 13 * aux_sym_4990 ^ 4 := by
    linarith only [e, h_step_21241, aux_sym_7858, aux_sym_4030, h_step_50044, aux_sym_6639]
  have h1 := mul_le_mul_of_nonneg_left aux_sym_7472 h_step_12026
  have h2 : D * (13 * aux_sym_4990 ^ 4) ≤ aux_sym_4990 * (13 * aux_sym_4990 ^ 4) := mul_le_mul_of_nonneg_right h_step_8621 (by positivity)
  have aux_sym_6595 : aux_sym_4990 * (13 * aux_sym_4990 ^ 4) = 13 * aux_sym_4990 ^ 5 := by ring
  have h_step_1224 : aux_sym_4990 ^ 5 ≤ aux_sym_4990 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, aux_sym_6595, h_step_1224, pow_nonneg h_step_49122.le 6]

theorem aux_le_lem_497 {k r s c l S B : ℝ} (h_step_33617 : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (h_step_49122 : 0 < S)
    (h_step_18879 : 1 ≤ c) (hL : l ≤ S) (h_step_49687 : s ≤ k * B) (hBS : k * B ≤ S) (h_step_4423 : k * r ≤ S) (hs0 : 0 ≤ s)
    (h_step_17229 : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul h_step_33617 hsq (sq_nonneg _) h_step_49122.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [h_step_18879]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb h_step_49122.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have aux_sym_7472 : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, h_step_49687, hBS]
  have h_step_10441 : 2 * k * r ≤ 2 * S := by linarith only [h_step_4423]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right h_step_10441 (by linarith only [hs0, h_step_17229])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left aux_sym_7472 (by linarith only [h_step_49122])

end aux_sym_9833.Field.AuxNs305
