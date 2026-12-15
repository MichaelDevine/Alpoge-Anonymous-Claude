module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_76 (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp v W ≤ 1) :
    primeSpectrumIdealNormIdealDef_14 W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold primeSpectrumIdealNormIdealDef_14
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v core_arithmetic_eq_lem_15176 ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra h_mem_hyp_2832
    have h2 : condExp v W ≠ 2 := by have := hS v h_mem_hyp_2832; omega
    simp [Function.mem_support, h2] at core_arithmetic_eq_lem_15176

private lemma abs_le_lem_188 {n g : ℕ} (h : n ≤ 2 ^ g) : log n ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc log n ≤ log ((2 : ℝ) ^ g) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)
    _ = g * log 2 := by rw [Real.log_pow]
    _ ≤ g * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = g := mul_one _

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_72 (S : Finset (HeightOneSpectrum (𝓞 F))) {g : ℕ}
    (hS : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g) :
    (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ g := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hsum : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ g := by
    rw [← Real.log_prod fun v _ ↦ by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
    exact_mod_cast abs_le_lem_188 hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma discr_abs_le_lem_28 {g : ℕ} (h : (discr F).natAbs ≤ 2 ^ g) :
    1 + log |(discr F : ℝ)| ≤ g + 1 := by
  have := abs_le_lem_188 h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  linarith

theorem abelian_heights_eq_lem_1102 : IsArtinGaloisEqPred1106 := by
  intro A hA F _ _ S g ⟨hD, hS⟩ j ⟨W, p, hΔ, hj, matrix_linear_le_lem_250, hp, h_le_hyp_10920, h_eq_hyp_6070⟩
  subst hj
  have h := hA F W p hΔ hp h_le_hyp_10920 h_eq_hyp_6070
  have ha := (ideal_norm_ideal_le_of_prime_spectrum_lem_76 W S matrix_linear_le_lem_250).trans (ideal_norm_ideal_le_of_prime_spectrum_lem_72 S hS)
  have hl := discr_abs_le_lem_28 hD
  have hB : (0 : ℝ) ≤ abelianHeightsDef_706 A (finrank ℚ F) := Nat.cast_nonneg _
  unfold core_arithmetic_eq_lem_2766
  push_cast
  nlinarith

end Corollaries.AbelianHeightsNs352
