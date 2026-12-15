module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve

private theorem val_le_of_prime_spectrum_lem_56 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)

private theorem abelian_heights_prop_of_prime_spectrum_lem_10 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    IntegralAt v (W.baseChange ℚ) := by
  simp only [IntegralAt, DivAt, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  exact ⟨val_le_of_prime_spectrum_lem_56 v _, val_le_of_prime_spectrum_lem_56 v _,
    val_le_of_prime_spectrum_lem_56 v _, val_le_of_prime_spectrum_lem_56 v _, val_le_of_prime_spectrum_lem_56 v _⟩

private theorem val_eq_of_prime_spectrum_coprime_lem (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ}
    (h : IsCoprime a b) : v.valuation ℚ (a : ℚ) = 1 ∨ v.valuation ℚ (b : ℚ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hq : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
  by_contra coeff_ne_zero_of_val_lem
  rw [not_or] at coeff_ne_zero_of_val_lem
  have ha := lt_of_le_of_ne (val_le_of_prime_spectrum_lem_56 v a) coeff_ne_zero_of_val_lem.1
  have hb := lt_of_le_of_ne (val_le_of_prime_spectrum_lem_56 v b) coeff_ne_zero_of_val_lem.2
  have hlt : v.valuation ℚ ((x : ℚ) * a + y * b) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' (val_le_of_prime_spectrum_lem_56 v x)).trans_lt ha
    · exact (mul_le_of_le_one_left' (val_le_of_prime_spectrum_lem_56 v y)).trans_lt hb
  rw [hq, map_one] at hlt
  exact lt_irrefl _ hlt

theorem abelian_heights_ne_zero_lem_394 : IsArtinGaloisEqPred594 := by
  intro hunit W hΔ hcop
  have h_step_hyp_55418 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have matrix_linear_eq_lem_5150 (v : HeightOneSpectrum (𝓞 ℚ)) : condExp v (W.baseChange ℚ) ≠ 2 := by
    have := hunit ℚ v _ h_step_hyp_55418 (abelian_heights_prop_of_prime_spectrum_lem_10 v W) (by
      simpa [baseChange, map_Δ, map_c₄] using val_eq_of_prime_spectrum_coprime_lem v hcop)
    omega
  simp [primeSpectrumIdealNormIdealDef_14, matrix_linear_eq_lem_5150]

end Corollaries.AbelianHeightsNs352
