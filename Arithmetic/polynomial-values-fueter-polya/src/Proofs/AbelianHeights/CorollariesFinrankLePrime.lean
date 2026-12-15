module
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236

@[expose] public section

namespace Corollaries

open Module NumberField IsDedekindDomain

theorem finrank_le_of_prime_lem_4 (hS : PrimeSpectrumIdealFinrankStruct) {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime) (hj : IsIntegral ℤ (jInv W))
    (h : IsZmodExistsPred10 W p) : p ≤ 144 * finrank ℚ K + 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← (Ideal.liesOver_iff _ _).mp hQP]
      exact Ideal.subset_span rfl
    simpa using hmem
  have h_ne_zero_hyp_604 : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hpQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.isPrime, h_ne_zero_hyp_604⟩
  have core_arithmetic_eq_lem_15176 : v.valuation K (jInv W) ≤ 1 := by
    have h_step_hyp_45132 : ((⟨jInv W, hj⟩ : 𝓞 K) : K) = jInv W := rfl
    rw [← h_step_hyp_45132]
    exact v.valuation_le_one (K := K) (⟨jInv W, hj⟩ : 𝓞 K)
  exact hS K W p v hΔ hp hpQ core_arithmetic_eq_lem_15176 h

end Corollaries
