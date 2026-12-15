module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma ideal_norm_ideal_eq_of_prime_spectrum_lem_36 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) :
    log (Ideal.absNorm w.asIdeal : ℝ) =
      w.asIdeal.inertiaDeg (𝓞 K) * log (Ideal.absNorm q.asIdeal : ℝ) := by
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  rw [← Ideal.absNorm_pow_inertiaDeg q.asIdeal w.asIdeal, Nat.cast_pow, Real.log_pow]

theorem artin_galois_prop_of_prime_spectrum_galois_lem_20 (h_step_hyp_56518 : PrimeSpectrumIdealNormIdealStruct22) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ρ j₁ j₂ : L) (p N A : ℕ) (hp : p.Prime) (hN : 0 < N)
    (hA : A ≤ 10 ^ 8 * p * N) (hρ : ρ ≠ 0)
    (hbase : ∀ w, primeSpectrumPrimeSpectrumDef_8 p A w j₁ j₂ ≤ valPrimeSpectrumDef_6 w ρ)
    (hsize : ∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3))
    (q : HeightOneSpectrum (𝓞 K)) (S : Set (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) (g₀ : ℝ) (hg₀ : 0 ≤ g₀)
    (h_eq_hyp_1620 : ∀ w ∈ S, PrimeSpectrumMatrixDetStruct p A N ρ j₁ j₂ w
      (g₀ * w.asIdeal.ramificationIdx (𝓞 K)))
    (c₀ : ℕ) (h_step_hyp_44462 : (finrank K L : ℝ) ≤ c₀ * ∑ᶠ (w) (_ : w ∈ S),
      (w.asIdeal.ramificationIdx (𝓞 K) *
        w.asIdeal.inertiaDeg (𝓞 K) : ℝ)) :
    g₀ * log (Ideal.absNorm q.asIdeal) ≤
      c₀ * finrank ℚ K * (2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)) := by
  classical
  let g : HeightOneSpectrum (𝓞 L) → ℝ :=
    S.indicator fun w => g₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ)
  have hg : ∀ w, 0 ≤ g w := fun w =>
    Set.indicator_nonneg (fun w _ => mul_nonneg hg₀ (Nat.cast_nonneg _)) w
  have hloc : ∀ w, PrimeSpectrumMatrixDetStruct p A N ρ j₁ j₂ w (g w) := by
    intro w
    by_cases hw : w ∈ S
    · simp only [g, Set.indicator_of_mem hw]
      exact h_eq_hyp_1620 w hw
    · simp only [g, Set.indicator_of_notMem hw, PrimeSpectrumMatrixDetStruct, mul_zero, add_zero]
      exact hbase w
  have h_eq_hyp_3130 := h_step_hyp_56518 L ρ j₁ j₂ p N A g hp hN hA hρ hg hloc hsize
  have hsum : ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ) =
      g₀ * log (Ideal.absNorm q.asIdeal : ℝ) * ∑ᶠ (w) (_ : w ∈ S),
        (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) : ℝ) := by
    rw [mul_finsum_mem, finsum_mem_def]
    refine finsum_congr fun w => ?_
    by_cases hw : w ∈ S
    · simp only [g, Set.indicator_of_mem hw]
      rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_36 q w (hS w hw)]
      ring
    · simp only [g, Set.indicator_of_notMem hw, zero_mul]
  have IsPolyCoeffNatDegLePred6 : (finrank ℚ L : ℝ) = finrank ℚ K * finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hLK : (0 : ℝ) < finrank K L := Nat.cast_pos.2 Module.finrank_pos
  have h_step_hyp_35326 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hlq : 0 ≤ log (Ideal.absNorm q.asIdeal : ℝ) := Real.log_natCast_nonneg _
  rw [hsum, IsPolyCoeffNatDegLePred6, div_le_iff₀ (mul_pos h_step_hyp_35326 hLK)] at h_eq_hyp_3130
  refine le_of_mul_le_mul_right ?_ hLK
  calc g₀ * log (Ideal.absNorm q.asIdeal : ℝ) * finrank K L
      ≤ g₀ * log (Ideal.absNorm q.asIdeal : ℝ) * (c₀ * ∑ᶠ (w) (_ : w ∈ S),
        (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) : ℝ)) :=
        mul_le_mul_of_nonneg_left h_step_hyp_44462 (mul_nonneg hg₀ hlq)
    _ = c₀ * (g₀ * log (Ideal.absNorm q.asIdeal : ℝ) * ∑ᶠ (w) (_ : w ∈ S),
        (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) : ℝ)) := by ring
    _ ≤ c₀ * ((2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)) * (finrank ℚ K * finrank K L)) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_3130 (Nat.cast_nonneg _)
    _ = c₀ * finrank ℚ K * (2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)) * finrank K L := by ring

end Corollaries
