module
public import Proofs.Weierstrass.WeierstrassRingHomComplex

@[expose] public section

namespace AuxNs3019

open Module NumberField IsDedekindDomain

theorem finrank_le_of_weierstrass_number_field_lem_7 (hS : weierstrassNumberFieldFinrankDef_39) {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime) (hj : IsIntegral ℤ (aux_sym_4971 W))
    (h : weierstrassZmodDef_2 W p) : p ≤ 144 * finrank ℚ K + 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← (Ideal.liesOver_iff _ _).mp hQP]
      exact Ideal.subset_span rfl
    simpa using hmem
  have h_step_17208 : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hpQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.isPrime, h_step_17208⟩
  have aux_sym_6589 : v.valuation K (aux_sym_4971 W) ≤ 1 := by
    have h_step_39851 : ((⟨aux_sym_4971 W, hj⟩ : 𝓞 K) : K) = aux_sym_4971 W := rfl
    rw [← h_step_39851]
    exact v.valuation_le_one (K := K) (⟨aux_sym_4971 W, hj⟩ : 𝓞 K)
  exact hS K W p v hΔ hp hpQ aux_sym_6589 h

end AuxNs3019
