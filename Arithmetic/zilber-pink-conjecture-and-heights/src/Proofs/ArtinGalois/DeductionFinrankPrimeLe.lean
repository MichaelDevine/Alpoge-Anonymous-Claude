import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionGaloisFinrankLog
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionNormEqZero
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdeal
import Proofs.ZetaLSeries.DeductionSuppSubsetMvpoly

namespace Deduction
namespace ConvexMeasureNs364

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem finrank_prime_le_lem (σ : Gal(L/K)) (n : ℕ) :
    (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) ≤
      cardNcardAbsDef σ * Module.finrank ℚ L * (if IsPrimePow n then (1 : ℝ) else 0) := by
  have hG : (0 : ℝ) < Nat.card Gal(L/K) := by exact_mod_cast Nat.card_pos
  have hC : (1 : ℝ) ≤ ({τ | IsConj σ τ} : Set Gal(L/K)).ncard := by
    have : 0 < ({τ | IsConj σ τ} : Set Gal(L/K)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨σ, IsConj.refl σ⟩
    exact_mod_cast this
  have hL : (0 : ℝ) ≤ Module.finrank ℚ L := by positivity
  have hD : (0 : ℝ) ≤ cardNcardAbsDef σ * Module.finrank ℚ L := by
    unfold cardNcardAbsDef; positivity
  rcases lt_or_ge n 2 with hn | hn
  · have h0 : ArtinGaloisNs2122.idealNormIdealNcardDef σ n = 0 := by
      unfold ArtinGaloisNs2122.idealNormIdealNcardDef
      convert Set.ncard_empty (HeightOneSpectrum (𝓞 K)) using 2
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ core_arithmetic_eq_lem_15176
      interval_cases n
      · exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 core_arithmetic_eq_lem_15176)
      · exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 core_arithmetic_eq_lem_15176)
    rw [h0]; simp only [Nat.cast_zero]
    split_ifs <;> nlinarith
  · have diff_on_diff_exists_lem_8 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h1 := ArtinGaloisNs2122.log_le_lem_752 σ n
    have h2 := ArtinGaloisNs2122.finrank_card_le_lem_36 σ n
    have hc0 : (0 : ℝ) ≤ ArtinGaloisNs2122.idealNormIdealNcardDef σ n := Nat.cast_nonneg _
    have h3 : (Nat.card Gal(L/K) : ℝ) * ((ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) * Real.log n) ≤
        Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
      le_trans (mul_le_mul_of_nonneg_left h1 hG.le) h2
    split_ifs with hpp
    · have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have h4 : (Nat.card Gal(L/K) : ℝ) * (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) ≤ Module.finrank ℚ L := by
        have : (Nat.card Gal(L/K) : ℝ) * (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) * Real.log n ≤
            Module.finrank ℚ L * Real.log n := by
          nlinarith [mul_le_mul_of_nonneg_left hΛ hL]
        exact le_of_mul_le_mul_right this diff_on_diff_exists_lem_8
      have h5 : (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) ≤ Module.finrank ℚ L / Nat.card Gal(L/K) := by
        rw [le_div_iff₀ hG]; linarith
      have core_arithmetic_eq_lem_23628 : Module.finrank ℚ L / (Nat.card Gal(L/K) : ℝ) ≤
          cardNcardAbsDef σ * Module.finrank ℚ L := by
        unfold cardNcardAbsDef
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG]
        nlinarith
      linarith
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
      rw [hΛ, mul_zero] at h3
      have : (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) * Real.log n ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hG hcon]
      have : (ArtinGaloisNs2122.idealNormIdealNcardDef σ n : ℝ) ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hcon diff_on_diff_exists_lem_8]
      simp only [mul_zero]
      exact this

theorem finrank_prime_card_le_lem (σ : Gal(L/K)) (x : ℝ) (hx : 0 ≤ x) :
    (IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) ≤
      cardNcardAbsDef σ * Module.finrank ℚ L * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
  rw [ArtinGaloisNs2122.sum_mem_lem_1184, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := finrank_prime_le_lem σ n
  split_ifs at this ⊢ <;> simpa using this

end ConvexMeasureNs364
end Deduction
