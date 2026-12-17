module
public import Proofs.Galois.GaloisNumberFieldMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem log_eq_lem_92 (w : aux_sym_7730 L) (q : ℕ) (y : L) :
    aux_sym_7136 w q y = -((WithZero.log (w.valuation L y) : ℤ) : ℝ) / (aux_sym_61 w (q : L) : ℝ) := by
  simp [aux_sym_7136, aux_sym_61]

private theorem aux_lt_lem_340 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) : (0 : ℝ) < aux_sym_61 w (q : L) := by
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_2439
  have h := (WithZero.log_lt_log h0 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  have : (0 : ℤ) < aux_sym_61 w (q : L) := by
    unfold aux_sym_61
    omega
  exact_mod_cast this

private theorem aux_eq_zero_lem_2023 (w : aux_sym_7730 L) (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    aux_sym_7136 w q y = 0 := by
  rw [log_eq_lem_92, h, WithZero.log_one]
  simp

private theorem aux_lt_lem_626 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0)
    (h : w.valuation L y < 1) : 0 < aux_sym_7136 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  rw [log_eq_lem_92]
  have : (0 : ℝ) < -((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by
    have : ((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by exact_mod_cast hl
    linarith
  exact div_pos this (aux_lt_lem_340 hw)

private theorem aux_lt_lem_994 {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {y : L}
    (h : 1 < w.valuation L y) : aux_sym_7136 w q y < 0 := by
  have h0 : w.valuation L y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hl := (WithZero.log_lt_log one_ne_zero h0).2 h
  rw [WithZero.log_one] at hl
  rw [log_eq_lem_92]
  have : -((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by
    have : (0 : ℝ) < ((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by exact_mod_cast hl
    linarith
  exact div_neg_of_neg_of_pos this (aux_lt_lem_340 hw)

private theorem aux_eq_lem_1031 (w : aux_sym_7730 L) (q : ℕ) (y : L) : aux_sym_7136 w q y⁻¹ = -aux_sym_7136 w q y := by
  rw [log_eq_lem_92, log_eq_lem_92, map_inv₀, WithZero.log_inv]
  push_cast
  ring

private theorem aux_eq_lem_5814 (w : aux_sym_7730 L) (q : ℕ) (y : L) : aux_sym_7136 w q (-(y ^ 2)⁻¹) = -2 * aux_sym_7136 w q y := by
  rw [log_eq_lem_92, log_eq_lem_92, Valuation.map_neg, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  push_cast
  ring

theorem aux_lem_14693 : numberFieldDef_72 := by
  intro L _ _ w q y hy0 hy1 hw
  have h_step_25047 : (1 : L) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have h_step_33862 : aux_sym_7136 w q 1 = 0 := aux_eq_zero_lem_2023 w q (map_one _)
  have h_step_35647 : aux_sym_7136 w q (-1) = 0 := aux_eq_zero_lem_2023 w q (by rw [Valuation.map_neg, map_one])
  rcases lt_trichotomy (w.valuation L y) 1 with h | h | h
  ·
    have hv1 : w.valuation L (1 - y) = 1 := Valuation.map_one_sub_of_lt _ h
    have hpos := aux_lt_lem_626 hw hy0 h
    have h1 := aux_eq_zero_lem_2023 w q hv1
    refine ⟨0, by simpa [auxDef_3566] using h.le, ?_, fun hu => absurd hu.1 h.ne⟩
    simp only [auxDef_2750, auxDef_3566, auxDef_2744, Matrix.cons_val_zero, h1, h_step_33862]
    simp only [max_def]
    split_ifs <;> linarith
  ·
    have hle : w.valuation L (1 - y) ≤ 1 := Valuation.map_sub_le _ (map_one _).le h.le
    have h0 := aux_eq_zero_lem_2023 w q h
    rcases hle.lt_or_eq with h' | h'
    · have hpos := aux_lt_lem_626 hw h_step_25047 h'
      refine ⟨1, by simpa [auxDef_3566] using h'.le, ?_, fun hu => absurd hu.2 h'.ne⟩
      simp only [auxDef_2750, auxDef_3566, auxDef_2744, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h_step_35647]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 := aux_eq_zero_lem_2023 w q h'
      refine ⟨0, by simpa [auxDef_3566] using h.le, ?_, fun _ => by simpa [auxDef_3566] using h0⟩
      simp only [auxDef_2750, auxDef_3566, auxDef_2744, Matrix.cons_val_zero, h0, h1, h_step_33862]
      simp only [max_def]
      split_ifs <;> linarith
  ·
    have hv1 : w.valuation L (1 - y) = w.valuation L y := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    have hneg := aux_lt_lem_994 hw h
    have h_step_25078 := aux_lt_lem_994 hw (hv1 ▸ h)
    refine ⟨2, ?_, ?_, fun hu => absurd hu.1 h.ne'⟩
    · change w.valuation L y⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le
    · change auxDef_2750 (aux_sym_7136 w q) y = aux_sym_7136 w q y⁻¹ - aux_sym_7136 w q (-(y ^ 2)⁻¹)
      rw [aux_eq_lem_1031, aux_eq_lem_5814, auxDef_2750]
      have aux_sym_6589 := log_eq_lem_92 w q (1 - y)
      rw [hv1, ← log_eq_lem_92] at aux_sym_6589
      rw [aux_sym_6589]
      simp only [max_def]
      split_ifs <;> linarith

end aux_sym_5167.aux_sym_10678.AuxNs6472
