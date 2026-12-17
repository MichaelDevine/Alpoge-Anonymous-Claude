import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.NumberField.NumberFieldSubgroupComplexEq2
import Proofs.Galois.GaloisNumberFieldFinrankLe16
import Proofs.Galois.GaloisNumberFieldIdealLe7

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem complex_norm_eq_lem_45 (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) : ‖((ψ σ : ℂˣ) : ℂ)‖ = 1 :=
  complex_norm_eq_lem_29 ψ σ

theorem aux_eq_zero_lem_1756 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (complex_sum_aux_2 hr σ n).im = 0 :=
  aux_eq_zero_lem_842 hr hab σ n

theorem card_le_lem_336 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * idealLogFinsetDef_2 σ n ≤ (complex_sum_aux_2 hr σ n).re :=
  card_le_lem_316 hr hab σ n

theorem log_finset_le_lem_46 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((complex_sum_aux_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * idealLogFinsetDef_2 σ n) ≤
      2 * numberFieldLogDef_3 L * Real.log x :=
  log_finset_le_lem_27 hr hab σ x hx

theorem aux_le_lem_8765 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ idealLogFinsetDef_2 σ n :=
  aux_le_lem_9749 σ n

theorem log_eq_of_prime_lem_2 (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    idealLogFinsetDef_2 σ p = (idealDef_27 σ p : ℝ) * Real.log p :=
  log_eq_of_prime_lem σ hp

theorem log_le_lem_399 (σ : Gal(L/K)) (n : ℕ) :
    (idealDef_27 σ n : ℝ) * Real.log n ≤ idealLogFinsetDef_2 σ n :=
  log_le_lem_164 σ n

theorem finrank_card_le_lem_6 (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * idealLogFinsetDef_2 σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
  finrank_card_le_lem_7 σ n

theorem finset_sum_eq_lem_94 (σ : Gal(L/K)) (x : ℝ) :
    (numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (idealDef_27 σ n : ℝ) :=
  finset_sum_eq_lem_41 σ x

end

end AuxNs4586
end AuxNs288
