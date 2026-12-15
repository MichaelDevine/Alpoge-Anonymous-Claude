module
public import Proofs.CoreArithmetic.PolynomialRingsNs1784CoreArithmeticMem

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
open AbcStatement MvPolynomial

theorem polynomial_rings_mem_of_ideal_prime_lem (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O)
    (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b))
    (hq : ∀ s : P.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {y : P.K}
    (hy : P.ArtinGaloisRegularNs b q y) : y ∈ O := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hs1 := hq s hs
  have hs0 : (s : P.K) ≠ 0 := by
    rintro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have hinv : (s : P.K)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, hs1, inv_one])
  rw [← inv_mul_cancel_left₀ hs0 y]
  exact O.mul_mem _ _ hinv (core_arithmetic_mem_lem_1030 P O b hQ hx hsy)

theorem val_exists_of_ideal_prime_lem (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b))
    (hq : ∀ s : P.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : P.g j = 1) {u : P.K}
    (hu : P.IsPrimeExistsPred4 b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.artin_galois_eq_lem_7100 b, O.valuation s = 1 ∧ s * u ∈ P.artin_galois_eq_lem_7100 b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  simp only [hj, map_one, one_pow, one_mul] at h1 h2
  have hle := (O.valuation_le_one_iff u).2 (polynomial_rings_mem_of_ideal_prime_lem P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff u⁻¹).2 (polynomial_rings_mem_of_ideal_prime_lem P O b hQ hx q hq h2)
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, artin_galois_eq_lem_9628⟩ := h1
    exact ⟨s, s.2, hq s hs, artin_galois_eq_lem_9628⟩

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
