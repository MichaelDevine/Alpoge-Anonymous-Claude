module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma convex_measure_dvd_lem_8 (x : ℤ) (p : ℕ) :
    ∃ k : ℕ, (if (p : ℤ) ∣ x then p ^ 2 else p) = p ^ k := by
  split_ifs
  · exact ⟨2, rfl⟩
  · exact ⟨1, (pow_one p).symm⟩

theorem convex_measure_eq_lem_1390 : IsConvexMeasureEqPred80 := by
  intro h_step_hyp_25126 h_step_hyp_23672 h_eq_hyp_2986 W M f a _ hE hf
  obtain ⟨-, polynomial_rings_lt_lem_106, hrec⟩ := hE
  have h_le_hyp_6916 : a 1 ≠ 0 := by rw [polynomial_rings_lt_lem_106]; exact one_ne_zero
  unfold abelianHeightsDef_422 prodDef_90
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨k, hk⟩ := convex_measure_dvd_lem_8 W.c₄ p
    obtain ⟨l, hl⟩ := convex_measure_dvd_lem_8 W.c₄ q
    simp only [Function.onFun]
    rw [hk, hl, ← Nat.coprime_iff_isRelPrime]
    exact Nat.coprime_pow_primes k l (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hpq
  · intro p hp
    obtain ⟨hpp, h_not_hyp_16, -⟩ := Nat.mem_primeFactors.1 hp
    have hdvd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 h_not_hyp_16
    have core_arithmetic_exists_lem_630 : ∀ n, a (p * n) = cardZmodDef W p * a n := by
      intro n
      simp [hrec p n hpp, abelianHeightsDef_278, hdvd]
    have matrix_linear_mem_lem_1702 := (h_step_hyp_25126 W p hpp).2 hdvd
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at matrix_linear_mem_lem_1702
      have h0 : cardZmodDef W p = 0 := (pow_eq_zero_iff two_ne_zero).1 matrix_linear_mem_lem_1702
      exact h_eq_hyp_2986 M p f a hpp hf h_le_hyp_6916 fun n => by rw [core_arithmetic_exists_lem_630, h0, zero_mul]
    · exact h_step_hyp_23672 M p f a (cardZmodDef W p) hpp hf h_le_hyp_6916 core_arithmetic_exists_lem_630

end Corollaries
