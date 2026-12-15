module
public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 Filter

private lemma core_arithmetic_le_of_prime_lem_92 (h_step_hyp_36928 : IsDerivCoeffNormExistsPred) (f : ℕ → ℤ → ℤ → ℕ) (p : Nat.Primes)
    (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) : 1 ≤ polynomialRingsDef_60 f p := by
  have h5 : 5 ≤ (p : ℕ) := p.2.five_le_of_ne_two_of_ne_three h2 h3
  rw [polynomialRingsDef_60, ite_eq_right (by omega)]
  exact (h_step_hyp_36928 p h5).2.2

private lemma prod_le_of_prime_lem_2 (h_step_hyp_36928 : IsDerivCoeffNormExistsPred) (h_step_hyp_60278 : IsHasSumAbsSumLePred)
    (f : ℕ → ℤ → ℤ → ℕ) (two three : Nat.Primes) (h2 : (two : ℕ) = 2) (h3 : (three : ℕ) = 3)
    (s : Finset Nat.Primes) (hs : {two, three} ⊆ s) :
    sumDef_318 f 2 * sumDef_318 f 3 ≤ ∏ p ∈ s, polynomialRingsDef_60 f p := by
  have h_prod_mem_hyp_4 : 1 ≤ ∏ p ∈ s \ {two, three}, polynomialRingsDef_60 f p := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact core_arithmetic_le_of_prime_lem_92 h_step_hyp_36928 f p (fun h => hp.2.1 (Subtype.ext (h.trans h2.symm)))
      (fun h => hp.2.2 (Subtype.ext (h.trans h3.symm)))
  have coeff_ne_zero_of_val_lem : two ≠ three := ne_of_apply_ne (fun p : Nat.Primes => (p : ℕ)) (by omega)
  rw [← Finset.prod_sdiff hs, Finset.prod_pair coeff_ne_zero_of_val_lem, h2, h3, polynomialRingsDef_60, polynomialRingsDef_60,
    ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have core_arithmetic_exists_lem_718 := (h_step_hyp_60278 f 2 (Or.inl rfl)).2.1
  have h_le_hyp_7358 := (h_step_hyp_60278 f 3 (Or.inr rfl)).2.1
  exact le_mul_of_one_le_left (mul_pos core_arithmetic_exists_lem_718 h_le_hyp_7358).le h_prod_mem_hyp_4

theorem core_arithmetic_eq_lem_6380 : IsCoreArithmeticEqPred2628 := by
  intro h_step_hyp_16146 h_step_hyp_36928 h_step_hyp_60278 h_step_hyp_32798 f hf
  obtain ⟨hmul, -⟩ := h_step_hyp_16146 f hf
  refine ⟨hmul, mul_pos ?_ ?_⟩
  · exact add_pos (h_step_hyp_32798 1 (Or.inl rfl)).2.1 (h_step_hyp_32798 (-1) (Or.inr rfl)).2.1
  · have core_arithmetic_exists_lem_718 := (h_step_hyp_60278 f 2 (Or.inl rfl)).2.1
    have h_le_hyp_7358 := (h_step_hyp_60278 f 3 (Or.inr rfl)).2.1
    exact (mul_pos core_arithmetic_exists_lem_718 h_le_hyp_7358).trans_le <| ge_of_tendsto hmul.hasProd <|
      (eventually_ge_atTop _).mono <|
        prod_le_of_prime_lem_2 h_step_hyp_36928 h_step_hyp_60278 f ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ rfl rfl

end Corollaries.ConductorCount
