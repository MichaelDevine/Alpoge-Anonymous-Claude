module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem val_eq_lem_398 (w : CoreArithmeticInjNs2 L) (q : ℕ) (y : L) :
    matrix_linear_eventually_lem_124 w q y = -((WithZero.log (w.valuation L y) : ℤ) : ℝ) / (nat_deg_exists_lem w (q : L) : ℝ) := by
  simp [matrix_linear_eventually_lem_124, nat_deg_exists_lem]

private theorem abelian_heights_ne_zero_lem_76 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) : (0 : ℝ) < nat_deg_exists_lem w (q : L) := by
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr polynomial_rings_eq_lem_1442
  have h := (WithZero.log_lt_log h0 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  have : (0 : ℤ) < nat_deg_exists_lem w (q : L) := by
    unfold nat_deg_exists_lem
    omega
  exact_mod_cast this

private theorem abelian_heights_eq_zero_of_val_lem_8 (w : CoreArithmeticInjNs2 L) (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    matrix_linear_eventually_lem_124 w q y = 0 := by
  rw [val_eq_lem_398, h, WithZero.log_one]
  simp

private theorem abelian_heights_lt_of_val_lem {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0)
    (h : w.valuation L y < 1) : 0 < matrix_linear_eventually_lem_124 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  rw [val_eq_lem_398]
  have : (0 : ℝ) < -((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by
    have : ((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by exact_mod_cast hl
    linarith
  exact div_pos this (abelian_heights_ne_zero_lem_76 hw)

private theorem abelian_heights_lt_of_val_lem_2 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {y : L}
    (h : 1 < w.valuation L y) : matrix_linear_eventually_lem_124 w q y < 0 := by
  have h0 : w.valuation L y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hl := (WithZero.log_lt_log one_ne_zero h0).2 h
  rw [WithZero.log_one] at hl
  rw [val_eq_lem_398]
  have : -((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by
    have : (0 : ℝ) < ((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by exact_mod_cast hl
    linarith
  exact div_neg_of_neg_of_pos this (abelian_heights_ne_zero_lem_76 hw)

private theorem abelian_heights_eq_lem_158 (w : CoreArithmeticInjNs2 L) (q : ℕ) (y : L) : matrix_linear_eventually_lem_124 w q y⁻¹ = -matrix_linear_eventually_lem_124 w q y := by
  rw [val_eq_lem_398, val_eq_lem_398, map_inv₀, WithZero.log_inv]
  push_cast
  ring

private theorem abelian_heights_eq_lem_1150 (w : CoreArithmeticInjNs2 L) (q : ℕ) (y : L) : matrix_linear_eventually_lem_124 w q (-(y ^ 2)⁻¹) = -2 * matrix_linear_eventually_lem_124 w q y := by
  rw [val_eq_lem_398, val_eq_lem_398, Valuation.map_neg, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  push_cast
  ring

theorem abelian_heights_ne_zero_lem_182 : ValStruct16 := by
  intro L _ _ w q y hy0 hy1 hw
  have h_step_hyp_28336 : (1 : L) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have h_step_hyp_38350 : matrix_linear_eventually_lem_124 w q 1 = 0 := abelian_heights_eq_zero_of_val_lem_8 w q (map_one _)
  have h_step_hyp_40386 : matrix_linear_eventually_lem_124 w q (-1) = 0 := abelian_heights_eq_zero_of_val_lem_8 w q (by rw [Valuation.map_neg, map_one])
  rcases lt_trichotomy (w.valuation L y) 1 with h | h | h
  ·
    have hv1 : w.valuation L (1 - y) = 1 := Valuation.map_one_sub_of_lt _ h
    have hpos := abelian_heights_lt_of_val_lem hw hy0 h
    have h1 := abelian_heights_eq_zero_of_val_lem_8 w q hv1
    refine ⟨0, by simpa [linearRecurrenceDef_50] using h.le, ?_, fun hu => absurd hu.1 h.ne⟩
    simp only [linearRecurrenceDef_36, linearRecurrenceDef_50, linearRecurrenceDef_34, Matrix.cons_val_zero, h1, h_step_hyp_38350]
    simp only [max_def]
    split_ifs <;> linarith
  ·
    have hle : w.valuation L (1 - y) ≤ 1 := Valuation.map_sub_le _ (map_one _).le h.le
    have h0 := abelian_heights_eq_zero_of_val_lem_8 w q h
    rcases hle.lt_or_eq with h' | h'
    · have hpos := abelian_heights_lt_of_val_lem hw h_step_hyp_28336 h'
      refine ⟨1, by simpa [linearRecurrenceDef_50] using h'.le, ?_, fun hu => absurd hu.2 h'.ne⟩
      simp only [linearRecurrenceDef_36, linearRecurrenceDef_50, linearRecurrenceDef_34, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h_step_hyp_40386]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 := abelian_heights_eq_zero_of_val_lem_8 w q h'
      refine ⟨0, by simpa [linearRecurrenceDef_50] using h.le, ?_, fun _ => by simpa [linearRecurrenceDef_50] using h0⟩
      simp only [linearRecurrenceDef_36, linearRecurrenceDef_50, linearRecurrenceDef_34, Matrix.cons_val_zero, h0, h1, h_step_hyp_38350]
      simp only [max_def]
      split_ifs <;> linarith
  ·
    have hv1 : w.valuation L (1 - y) = w.valuation L y := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    have hneg := abelian_heights_lt_of_val_lem_2 hw h
    have h_eventually_hyp_108 := abelian_heights_lt_of_val_lem_2 hw (hv1 ▸ h)
    refine ⟨2, ?_, ?_, fun hu => absurd hu.1 h.ne'⟩
    · change w.valuation L y⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le
    · change linearRecurrenceDef_36 (matrix_linear_eventually_lem_124 w q) y = matrix_linear_eventually_lem_124 w q y⁻¹ - matrix_linear_eventually_lem_124 w q (-(y ^ 2)⁻¹)
      rw [abelian_heights_eq_lem_158, abelian_heights_eq_lem_1150, linearRecurrenceDef_36]
      have core_arithmetic_eq_lem_15176 := val_eq_lem_398 w q (1 - y)
      rw [hv1, ← val_eq_lem_398] at core_arithmetic_eq_lem_15176
      rw [core_arithmetic_eq_lem_15176]
      simp only [max_def]
      split_ifs <;> linarith

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
