import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Complex.ComplexLogSum
import Proofs.Norm.ComplexNormExpLe5

namespace AuxNs288
namespace AuxNs1312

open Complex

private lemma complex_lem_156 (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) n =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n) σ]
    norm_cast

theorem aux_lem_8425 (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  unfold LSeriesSummable at h
  have he : LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) :=
    funext (complex_lem_156 σ)
  rw [he] at h
  exact Complex.summable_ofReal.mp h

theorem aux_le_lem_2304 (σ : ℝ) : 0 ≤ sumDef_158 σ := by
  unfold sumDef_158
  exact tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

theorem aux_le_lem_2630 (σ : ℝ) (hσ : 2 ≤ σ) : sumDef_158 σ ≤ 11 / 10 := by
  have hc : ∀ n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      1 * ArithmeticFunction.vonMangoldt n := by
    intro n
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, one_mul]
  have hb := Core.norm_le_of_complex_lem_69 (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 1 hc
    (σ : ℂ) (by simpa using hσ)
  have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      ((sumDef_158 σ : ℝ) : ℂ) := by
    unfold LSeries sumDef_158
    rw [Complex.ofReal_tsum]
    exact tsum_congr (complex_lem_156 σ)
  rw [hL, Complex.norm_real, Real.norm_eq_abs] at hb
  have := le_abs_self (sumDef_158 σ)
  linarith

theorem complex_norm_le_lem_7 (c : ℕ → ℂ) (d : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (σ : ℝ) (hσ : 1 < σ) :
    ‖LSeries c (σ : ℂ)‖ ≤ d * sumDef_158 σ := by
  have hle : ∀ n : ℕ, ‖LSeries.term c (σ : ℂ) n‖ ≤
      d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    intro n
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, Complex.ofReal_re]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hc n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have aux_sym_4289 : Summable fun n : ℕ => d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) :=
    (aux_lem_8425 σ hσ).mul_left d
  have hsn : Summable fun n : ℕ => ‖LSeries.term c (σ : ℂ) n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle aux_sym_4289
  unfold LSeries sumDef_158
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle aux_sym_4289)

end AuxNs1312
end AuxNs288
