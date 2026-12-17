import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3

namespace AuxNs288

open NumberField

noncomputable section

theorem le_of_number_field_lem_55 (K : Type) [Field K] [NumberField K] : 0 ≤ numberFieldLogDef_3 K := by
  unfold numberFieldLogDef_3
  apply Real.log_nonneg
  have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

theorem log_lt_of_number_field_finrank_lem_2 (K : Type) [Field K] [NumberField K] (h : 1 < Module.finrank ℚ K) :
    Real.log 2 < numberFieldLogDef_3 K := by
  unfold numberFieldLogDef_3
  have h1 : (2 : ℤ) < |discr K| := abs_discr_gt_two h
  have h2 : ((2 : ℤ) : ℝ) < ((|discr K| : ℤ) : ℝ) := Int.cast_lt.mpr h1
  have h3 : (2 : ℝ) < |(discr K : ℝ)| := by simpa [Int.cast_abs] using h2
  exact Real.log_lt_log (by norm_num) h3

private lemma log_le_lem_74 : (1 / 2 : ℝ) ≤ Real.log (9 / 4) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have hp := Real.exp_pos (1 / 2)
  nlinarith

theorem finrank_le_of_number_field_lem_16 (K : Type) [Field K] [NumberField K]
    (h : 1 < Module.finrank ℚ K) : (Module.finrank ℚ K : ℝ) ≤ 4 * numberFieldLogDef_3 K := by
  have aux_sym_1561 := abs_discr_ge h
  set n := Module.finrank ℚ K with hn
  have hpi := Real.pi_gt_three
  have hpos : (0 : ℝ) < 3 * Real.pi / 4 := by positivity
  have aux_sym_5417 : Real.log ((4 / 9 : ℝ) * (3 * Real.pi / 4) ^ n) ≤ numberFieldLogDef_3 K := by
    unfold numberFieldLogDef_3
    apply Real.log_le_log (by positivity)
    simpa [Int.cast_abs] using aux_sym_1561
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at aux_sym_5417
  have hb := log_le_lem_74
  have hinv : Real.log (4 / 9 : ℝ) = - Real.log (9 / 4) := by
    rw [show (4 / 9 : ℝ) = (9 / 4)⁻¹ by norm_num, Real.log_inv]
  have ha : Real.log (9 / 4) ≤ Real.log (3 * Real.pi / 4) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  rw [hinv] at aux_sym_5417
  nlinarith

theorem finrank_le_of_number_field_lem_17 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : (Module.finrank K L : ℝ) * numberFieldLogDef_3 K ≤ numberFieldLogDef_3 L := by
  have hE := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have hD : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact differentIdeal_ne_bot
  have hle : (discr K).natAbs ^ Module.finrank K L ≤ (discr L).natAbs := by
    rw [hE]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hD)
  have hle' : ((discr K).natAbs : ℝ) ^ Module.finrank K L ≤ ((discr L).natAbs : ℝ) := by
    exact_mod_cast hle
  have hK0 : (0 : ℝ) < ((discr K).natAbs : ℝ) := by
    have := Int.natAbs_pos.mpr (discr_ne_zero K)
    exact_mod_cast this
  have aux_sym_5417 := Real.log_le_log (by positivity) hle'
  rw [Real.log_pow] at aux_sym_5417
  unfold numberFieldLogDef_3
  simpa [Nat.cast_natAbs, Int.cast_abs] using aux_sym_5417

theorem AuxNs5096.mono {C C' : ℝ} (h : AuxNs5096 C) (hC : C ≤ C') : AuxNs5096 C' := by
  intro K L _ _ _ _ _ _ σ x hx
  refine (h K L σ x hx).trans ?_
  have hd : 0 ≤ cardDef_108 σ := by unfold cardDef_108; positivity
  have hl : 0 ≤ numberFieldLogDef_3 L := le_of_number_field_lem_55 L
  have h_step_13788 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hs : 0 ≤ √x := Real.sqrt_nonneg x
  have hr : 0 ≤ cardDef_108 σ * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) := by
    positivity
  have := mul_le_mul_of_nonneg_right hC hr
  simpa only [mul_assoc] using this

theorem AuxNs5242.mono {C C' : ℝ} (h : AuxNs5242 C) (hC : C ≤ C') : AuxNs5242 C' := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨v, aux_sym_6589, hp, hle⟩ := h K L σ hn
  exact ⟨v, aux_sym_6589, hp, hle.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩

end

end AuxNs288
