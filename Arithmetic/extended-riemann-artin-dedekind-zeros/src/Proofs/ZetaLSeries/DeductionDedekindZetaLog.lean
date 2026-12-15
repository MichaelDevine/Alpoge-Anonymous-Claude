import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ZetaLSeries.DeductionLseriesLog8
import Proofs.ArtinGalois.DeductionIdealCoprimeLe
import Proofs.ArtinGalois.DeductionPrimeSpectrumPrime
import Proofs.WittSubspace.DeductionIdealNormIdeal
import Proofs.ZetaLSeries.DeductionPrimeSpectrum16Part2
import Proofs.ZetaLSeries.DeductionDedekindZetaEq
import Proofs.ZetaLSeries.DeductionIdealNormIdealPart2
import Proofs.ZetaLSeries.DeductionDiffEq106
import Proofs.WittSubspace.DeductionWittSubspaceLe
import Proofs.ArtinGalois.DeductionIdeal70
import Proofs.WittSubspace.DeductionCombinatoricsGraphExists
import Proofs.WittSubspace.DeductionIdealLePrime
import Proofs.ArtinGalois.DeductionArtinGaloisNotPart2
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart3
import Proofs.ArtinGalois.DeductionArtinGalois1524
import Proofs.ZetaLSeries.DeductionLseriesNormLe

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

private lemma dedekind_zeta_log_le_of_galois_ideal_lem (hH : DiffNormStruct) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (WittSubspaceNs4.IdealCoprimeStruct K M m)] [Finite (WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ)] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∑ᶠ χ : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ, Real.log ‖(WittSubspaceNs4.artinGaloisDef_1524 hm χ).lseriesCoeffDef s‖ ≤
        Real.log (dedekindZeta K s).re + C := by
  have hB : ∀ χ : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ, χ ≠ 1 → ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖(WittSubspaceNs4.artinGaloisDef_1524 hm χ).lseriesCoeffDef s‖ ≤ B := fun χ hχ =>
    WittSubspaceNs4.norm_le_lem_1040 hH _ (WittSubspaceNs4.artin_galois_not_lem_16 hm χ hχ)
  classical
  choose! B hB using hB
  let _ := Fintype.ofFinite (WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ)
  refine ⟨∑ χ, Real.log (max (B χ) 1), fun s hs1 det_eq_lem_132 => ?_⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 : 1 < ((s : ℂ)).re := by simpa using hs1
  have hpos : ∀ χ : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ, 0 < ‖(WittSubspaceNs4.artinGaloisDef_1524 hm χ).lseriesCoeffDef s‖ :=
    fun χ => norm_pos_iff.mpr (ZetaLSeriesNs6.lseries_deriv_ne_zero_lem _ core_arithmetic_eq_of_has_deriv_lem_2)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ))]
  have h1 : Real.log ‖(WittSubspaceNs4.artinGaloisDef_1524 hm (1 : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ)).lseriesCoeffDef s‖ ≤
      Real.log (dedekindZeta K s).re :=
    Real.log_le_log (hpos 1) (WittSubspaceNs4.dedekind_zeta_norm_le_lem _ s hs1)
  have h2 : ∑ χ ∈ Finset.univ.erase (1 : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ),
      Real.log ‖(WittSubspaceNs4.artinGaloisDef_1524 hm χ).lseriesCoeffDef s‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ), Real.log (max (B χ) 1) := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    exact Real.log_le_log (hpos χ)
      ((hB χ (Finset.ne_of_mem_erase hχ) s hs1 det_eq_lem_132).trans (le_max_left _ _))
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ), Real.log (max (B χ) 1) ≤
      ∑ χ, Real.log (max (B χ) 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun χ _ _ => Real.log_nonneg (le_max_right _ _)
  linarith

private lemma finrank_card_le_of_galois_ideal_lem (hH : DiffNormStruct) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (WittSubspaceNs4.IdealCoprimeStruct K M m)] [Finite (WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ)] :
    (Nat.card (WittSubspaceNs4.IdealCoprimeStruct K M m) : ℝ) ≤ Module.finrank K M := by
  obtain ⟨C₁, hC₁⟩ := WittSubspaceNs4.dedekind_zeta_log_abs_eq_zero_lem K
  obtain ⟨C₂, hC₂⟩ := WittSubspaceNs4.dedekind_zeta_log_abs_eq_zero_lem M
  obtain ⟨C₃, h_lt_hyp_1176⟩ := WittSubspaceNs4.dedekind_zeta_prime_spectrum_ideal_eq_zero_lem M
  obtain ⟨C₄, h_le_hyp_8496⟩ := WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_le_lem_6 (K := K) (M := M) hm
  obtain ⟨C₅, h_le_hyp_6276⟩ := WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_le_lem_18 M
  obtain ⟨C₆, h_le_hyp_10510⟩ := dedekind_zeta_log_le_of_galois_ideal_lem hH K M m hm
  set h : ℝ := (Nat.card (WittSubspaceNs4.IdealCoprimeStruct K M m) : ℝ) with h_step_hyp_23056
  set n : ℝ := (Module.finrank K M : ℝ) with h_step_hyp_57984
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine WittSubspaceNs4.witt_subspace_le_of_log_lem h n (n * (C₁ + C₆) + h * (C₂ + C₃ + C₄ + C₅)) ?_
  filter_upwards [hC₁, hC₂, Ioo_mem_nhdsGT one_lt_two] with s hK hM hs
  obtain ⟨-, -, hK⟩ := hK
  obtain ⟨-, -, hM⟩ := hM
  obtain ⟨hs1, det_eq_lem_132⟩ := hs
  have hb := (h_lt_hyp_1176 s hs1).2.2
  have hcov : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))) ⊆
      {P | (Ideal.absNorm P.asIdeal).Prime} ∪ {P | ¬ (Ideal.absNorm P.asIdeal).Prime} := by
    intro P _
    by_cases hP : (Ideal.absNorm P.asIdeal).Prime
    · exact Set.mem_union_left _ hP
    · exact Set.mem_union_right _ hP
  have hc1 := WittSubspaceNs4.ideal_le_of_prime_spectrum_lem_6 hcov hs1
  have norm_le_lem_26 := WittSubspaceNs4.ideal_le_of_prime_spectrum_lem_2 {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) |
    (Ideal.absNorm P.asIdeal).Prime} {P | ¬ (Ideal.absNorm P.asIdeal).Prime} hs1
  have hc3 := h_le_hyp_8496 s hs1
  have h_eq_hyp_1426 := h_le_hyp_6276 s hs1
  have hd := WittSubspaceNs4.ideal_le_of_prime_spectrum_lem_6 (WittSubspaceNs4.ideal_coprime_le_lem K M m) hs1
  have he := WittSubspaceNs4.log_norm_prop_of_ideal_card_lem (M := M) hm s hs1
  have hf := h_le_hyp_10510 s hs1 det_eq_lem_132.le
  have hK' := (abs_le.mp hK).2
  have hM' := (abs_le.mp hM).1
  have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_left (show Real.log (1 / (s - 1)) ≤
    Real.log (dedekindZeta M s).re + C₂ by linarith) hh
  have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta M s).re ≤
    n * (WittSubspaceNs4.IsPrimeSpectrumIdealCoprimeExistsPred K M m).primeIdealZetaSum s + C₃ + C₄ + C₅ by linarith) hh
  have core_arithmetic_le_lem_3670 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hh
  have core_arithmetic_le_lem_3792 := mul_le_mul_of_nonneg_left (he.trans hf) hn
  have core_arithmetic_le_lem_5312 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta K s).re ≤
    Real.log (1 / (s - 1)) + C₁ by linarith) hn
  nlinarith [core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312]

theorem abs_eq_lem_444 (hH : DiffNormStruct) : GaloisIdealFinrankStruct8 := by
  intro K M _ _ _ _ _ _ m hm
  rw [← WittSubspaceNs4.card_eq_lem_450 K M m]
  rcases finite_or_infinite (WittSubspaceNs4.IdealCoprimeStruct K M m) with hfin | hinf
  · have := WittSubspaceNs4.artin_galois_eq_lem_6314 K M m
    have : Finite (WittSubspaceNs4.IdealCoprimeStruct K M m →* ℂˣ) := WittSubspaceNs4.core_arithmetic_eq_lem_21582
    exact_mod_cast finrank_card_le_of_galois_ideal_lem hH K M m hm
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end ArtinGaloisNs1706

end Deduction
