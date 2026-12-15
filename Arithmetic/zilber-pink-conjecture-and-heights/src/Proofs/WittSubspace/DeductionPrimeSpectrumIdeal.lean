import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma prime_spectrum_ideal_prop_of_ideal_norm_lem (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (T : Set (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal) (n : ℕ)
    (F : ℕ → ℝ) (hF0 : ∀ N : ℕ, n < N → F N = 0) (h_le_hyp_14574 : ∀ N : ℕ, 0 ≤ F N) :
    (Module.finrank K M : ℝ) * ∑ᶠ v ∈ T, F (Ideal.absNorm v.asIdeal) ≤
      ∑ᶠ w : HeightOneSpectrum (𝓞 M), F (Ideal.absNorm w.asIdeal) := by
  classical
  have h_finite_hyp_120 := ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n
  have h_finite_hyp_34 := ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := M) n
  set h_eq_hyp_2150 := h_finite_hyp_120.toFinset with hSK
  set IsMatrixLinearExistsPred296 := h_finite_hyp_34.toFinset with hSM
  set A := h_eq_hyp_2150.filter (· ∈ T) with hA
  set U : HeightOneSpectrum (𝓞 K) → Finset (HeightOneSpectrum (𝓞 M)) :=
    fun v => IsMatrixLinearExistsPred296.filter (fun w => w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)) with hU
  have hL : ∑ᶠ v ∈ T, F (Ideal.absNorm v.asIdeal) = ∑ v ∈ A, F (Ideal.absNorm v.asIdeal) := by
    apply finsum_mem_eq_sum_of_subset
    · rintro v ⟨h_step_hyp_43026, core_arithmetic_eq_lem_15176⟩
      rw [Function.mem_support] at core_arithmetic_eq_lem_15176
      rw [Finset.mem_coe, hA, Finset.mem_filter, hSK, Set.Finite.mem_toFinset]
      refine ⟨?_, h_step_hyp_43026⟩
      by_contra h
      have h' : n < Ideal.absNorm v.asIdeal := by simpa using h
      exact core_arithmetic_eq_lem_15176 (hF0 _ h')
    · intro v core_arithmetic_eq_lem_15176
      rw [Finset.mem_coe, hA, Finset.mem_filter] at core_arithmetic_eq_lem_15176
      exact core_arithmetic_eq_lem_15176.2
  have hR : ∑ᶠ w : HeightOneSpectrum (𝓞 M), F (Ideal.absNorm w.asIdeal) =
      ∑ w ∈ IsMatrixLinearExistsPred296, F (Ideal.absNorm w.asIdeal) := by
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Function.mem_support] at hw
    rw [Finset.mem_coe, hSM, Set.Finite.mem_toFinset]
    by_contra h
    have h' : n < Ideal.absNorm w.asIdeal := by simpa using h
    exact hw (hF0 _ h')
  have hcard : ∀ v ∈ A, (U v).card = Module.finrank K M := by
    intro v core_arithmetic_eq_lem_15176
    rw [hA, Finset.mem_filter, hSK, Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
    have h_eq_hyp_8526 : Ideal.absNorm v.asIdeal ≤ n := by simpa using core_arithmetic_eq_lem_15176.1
    have h_closed_hyp_32 : ((U v : Finset _) : Set (HeightOneSpectrum (𝓞 M))) =
        {w | w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)} := by
      ext w
      rw [Finset.mem_coe, hU, Finset.mem_filter, hSM, Set.Finite.mem_toFinset]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        have : Ideal.absNorm w.asIdeal ≤ n := by rw [(hT v core_arithmetic_eq_lem_15176.2).2 _ h]; exact h_eq_hyp_8526
        simpa using this
    have h_step_hyp_6472 : HeightOneSpectrum.asIdeal '' {w : HeightOneSpectrum (𝓞 M) |
        w.asIdeal ∈ v.asIdeal.primesOver (𝓞 M)} = v.asIdeal.primesOver (𝓞 M) := by
      ext P
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hP
        exact ⟨⟨P, hP.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP⟩, hP, rfl⟩
    rw [← Set.ncard_coe_finset, h_closed_hyp_32, ← Set.ncard_image_of_injective _
      (fun a b h => HeightOneSpectrum.ext h), h_step_hyp_6472, (hT v core_arithmetic_eq_lem_15176.2).1]
  have hsum : ∀ v ∈ A, ∑ w ∈ U v, F (Ideal.absNorm w.asIdeal) =
      (Module.finrank K M : ℝ) * F (Ideal.absNorm v.asIdeal) := by
    intro v core_arithmetic_eq_lem_15176
    have h_step_hyp_43026 : v ∈ T := (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2
    rw [Finset.sum_congr rfl (g := fun _ => F (Ideal.absNorm v.asIdeal)), Finset.sum_const,
      hcard v core_arithmetic_eq_lem_15176, nsmul_eq_mul]
    intro w hw
    rw [(hT v h_step_hyp_43026).2 _ (Finset.mem_filter.mp hw).2]
  have hdisj : (A : Set (HeightOneSpectrum (𝓞 K))).PairwiseDisjoint U := by
    intro v _ v' _ coeff_ne_zero_of_val_lem
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    apply coeff_ne_zero_of_val_lem
    have h1 := ((Finset.mem_filter.mp hw).2.2).over
    have h2 := ((Finset.mem_filter.mp hw').2.2).over
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hsub : A.biUnion U ⊆ IsMatrixLinearExistsPred296 := by
    intro w hw
    obtain ⟨v, -, hw⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp hw).1
  rw [hL, hR, Finset.mul_sum]
  calc ∑ v ∈ A, (Module.finrank K M : ℝ) * F (Ideal.absNorm v.asIdeal)
      = ∑ v ∈ A, ∑ w ∈ U v, F (Ideal.absNorm w.asIdeal) :=
        Finset.sum_congr rfl (fun v core_arithmetic_eq_lem_15176 => (hsum v core_arithmetic_eq_lem_15176).symm)
    _ = ∑ w ∈ A.biUnion U, F (Ideal.absNorm w.asIdeal) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ w ∈ IsMatrixLinearExistsPred296, F (Ideal.absNorm w.asIdeal) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => h_le_hyp_14574 _)

open scoped Classical in
theorem ideal_norm_ideal_le_of_prime_spectrum_lem_42 (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (T : Set (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal) (n : ℕ) :
    (Module.finrank K M : ℝ) * ∑ᶠ v ∈ T, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 M n := by
  have h0 : ∀ N : ℕ, n < N →
      (∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) = 0 := by
    intro N hN
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs with heq
    swap
    · rfl
    exfalso
    have schemes_curves_mem_lem_272 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have := Nat.le_self_pow schemes_curves_mem_lem_272 N
    omega
  have hnn : ∀ N : ℕ, 0 ≤ (∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) := by
    intro N
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact Real.log_natCast_nonneg N
    · exact le_refl 0
  exact prime_spectrum_ideal_prop_of_ideal_norm_lem K M T hT n
    (fun N => ∑ k ∈ Finset.Icc 1 n, (if N ^ k = n then Real.log (N : ℝ) else 0)) h0 hnn

end

end ArtinGaloisNs2122
end Deduction
