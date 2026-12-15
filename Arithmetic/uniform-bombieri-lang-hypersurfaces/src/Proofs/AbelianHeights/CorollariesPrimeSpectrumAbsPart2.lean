module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem prime_spectrum_abs_exists_lem (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v}.Finite := by
  have hsub : {w : HeightOneSpectrum (𝓞 L) | ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v} ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum (𝓞 L) |
        w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L))} := by
    rintro w ⟨v, core_arithmetic_eq_lem_15176, hw⟩
    refine Set.mem_biUnion core_arithmetic_eq_lem_15176 ?_
    show w.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    exact hw.ge
  exact (hS.biUnion fun v _ => Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot v.ne_bot)).subset hsub

theorem abelian_heights_prop_of_prime_spectrum_sum_lem [FiniteDimensional F L] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (m : ℕ) (γ c : ℝ) (hγ : 0 ≤ γ) (good : Fin m → HeightOneSpectrum (𝓞 L) → Prop)
    (hcover : ∀ w v, v ∈ S → IsPrimeSpectrumIdealPrimeSpectrumEqPred w v → ∃ k, good k w)
    (h_step_hyp_57742 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v
      then γ * primeSpectrumIdealPrimeSpectrumDef (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ c) :
    γ * ((∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) ≤ m * c := by
  set G : Set (HeightOneSpectrum (𝓞 L)) := {w | ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v} with h_step_hyp_17858
  have hG : G.Finite := prime_spectrum_abs_exists_lem (F := F) S hS
  set T := hG.toFinset with h_step_hyp_60652
  have IsPolyCoeffNatDegLePred6 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  set g : Fin m → HeightOneSpectrum (𝓞 L) → ℝ := fun k w =>
    (if good k w ∧ ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v then γ * primeSpectrumIdealPrimeSpectrumDef (F := F) w else 0) *
      log (Ideal.absNorm w.asIdeal) with hg
  have h_eq_hyp_538 : ∀ k, ∑ᶠ w, g k w = ∑ w ∈ T, g k w := by
    intro k
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [h_step_hyp_60652, Set.Finite.coe_toFinset]
    by_contra hwG
    apply hw
    have hn : ¬ (good k w ∧ ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) := fun h => hwG h.2
    simp only [g]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), zero_mul]
  have hleft : ∑ᶠ (w : HeightOneSpectrum (𝓞 L)) (_ : ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v),
      (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
      ∑ w ∈ T, (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal) :=
    finsum_mem_eq_finite_toFinset_sum _ hG
  have matrix_linear_exists_lem_288 : ∀ w ∈ T, γ * ((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) ≤
      ∑ k, g k w := by
    intro w hw
    obtain ⟨v, core_arithmetic_eq_lem_15176, hwv⟩ : w ∈ G := hG.mem_toFinset.mp hw
    obtain ⟨k, hk⟩ := hcover w v core_arithmetic_eq_lem_15176 hwv
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ g j w := by
      intro j _
      simp only [g]
      split_ifs
      · exact mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg _)) (log_natCast_nonneg _)
      · simp
    calc γ * ((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal)) = g k w := by
          simp only [g]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (And.intro hk ⟨v, core_arithmetic_eq_lem_15176, hwv⟩))]
          ring
      _ ≤ ∑ j, g j w := Finset.single_le_sum hnn (Finset.mem_univ k)
  rw [← prime_spectrum_sum_exists_lem (L := L) S hS, hleft, ← mul_div_assoc, Finset.mul_sum]
  calc (∑ w ∈ T, γ * ((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * log (Ideal.absNorm w.asIdeal))) /
        (finrank ℚ L : ℝ)
      ≤ (∑ w ∈ T, ∑ k, g k w) / (finrank ℚ L : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum matrix_linear_exists_lem_288) IsPolyCoeffNatDegLePred6
    _ = ∑ k, (∑ᶠ w, g k w) / (finrank ℚ L : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        simp only [h_eq_hyp_538]
    _ ≤ ∑ _k : Fin m, c := Finset.sum_le_sum fun k _ => h_step_hyp_57742 k
    _ = m * c := by simp

end Corollaries
