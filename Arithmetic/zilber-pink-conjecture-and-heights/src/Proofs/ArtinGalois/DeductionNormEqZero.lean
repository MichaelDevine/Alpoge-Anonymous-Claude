import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.CoreArithmetic.DeductionNormEq270
import Proofs.ArtinGalois.DeductionIdealNormIdealPart10
import Proofs.ArtinGalois.DeductionIdealNormIdealPart7

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem norm_eq_zero_lem_36 (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) : ‖((ψ σ : ℂˣ) : ℂ)‖ = 1 :=
  norm_eq_lem_270 ψ σ

theorem artin_galois_eq_zero_lem_810 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).im = 0 :=
  artin_galois_eq_zero_lem_364 hr hab σ n

theorem card_le_lem_966 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n ≤ (combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re :=
  card_le_lem_898 hr hab σ n

theorem log_card_sum_le_lem_72 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n) ≤
      2 * discrLogAbsDef L * Real.log x :=
  log_card_sum_le_lem_34 hr hab σ x hx

theorem log_prime_le_lem_4 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ IsPrimeSpectrumIdealNormIdealExistsPred22 σ n :=
  log_prime_le_lem_8 σ n

theorem log_eq_of_prime_lem_12 (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    IsPrimeSpectrumIdealNormIdealExistsPred22 σ p = (idealNormIdealNcardDef σ p : ℝ) * Real.log p :=
  log_eq_of_prime_lem_8 σ hp

theorem log_le_lem_752 (σ : Gal(L/K)) (n : ℕ) :
    (idealNormIdealNcardDef σ n : ℝ) * Real.log n ≤ IsPrimeSpectrumIdealNormIdealExistsPred22 σ n :=
  log_le_lem_326 σ n

theorem finrank_card_le_lem_36 (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
  finrank_card_le_lem_44 σ n

theorem sum_mem_lem_1184 (σ : Gal(L/K)) (x : ℝ) :
    (IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (idealNormIdealNcardDef σ n : ℝ) :=
  sum_mem_lem_484 σ x

end

end ArtinGaloisNs2122
end Deduction
