import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionIdealNormIdeal
import Proofs.WittSubspace.DeductionIdealLePrime
import Proofs.ZetaLSeries.DeductionDedekindZetaEq
import Proofs.ZetaLSeries.DeductionPrimeSpectrum16Part2
import Proofs.WittSubspace.DeductionIdealNormIdeal
import Proofs.ArtinGalois.DeductionPrimeSpectrumPrime
import Proofs.ArtinGalois.DeductionIdealDvd
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart18
import Proofs.ZetaLSeries.DeductionPrimeSpectrum16

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma ideal_norm_ideal_mem_of_prime_spectrum_galois_lem {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (mvpoly_poly_submodule_exists_lem_6 : ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal)
    (complex_analytic_ne_zero_lem_68 : ¬ IsInfPlaceIdealIdealExistsPred K F p.asIdeal) :
    (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card = Module.finrank K F ∧
      ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F), Ideal.absNorm P = Ideal.absNorm p.asIdeal := by
  obtain ⟨Q, hQ, hN⟩ := mvpoly_poly_submodule_exists_lem_6
  have matrix_linear_eq_lem_7668 : p.asIdeal.IsMaximal := p.isMaximal
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have hqm : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have h1 := Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))
  rw [hN] at h1
  have hqp : Q.under (𝓞 K) = p.asIdeal := by
    have hle : Q.under (𝓞 K) ≤ p.asIdeal := by
      have : (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) ≤ p.asIdeal := h1.ge
      have hpp : p.asIdeal.IsPrime := matrix_linear_eq_lem_7668.isPrime
      exact Ideal.IsPrime.le_of_pow_le this
    exact hqm.eq_of_le matrix_linear_eq_lem_7668.ne_top hle
  have hlo : Q.LiesOver p.asIdeal := ⟨hqp.symm⟩
  have hf1 : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [hqp] at h1
    have h2 : Ideal.absNorm p.asIdeal ^ Q.inertiaDeg (𝓞 K) = Ideal.absNorm p.asIdeal ^ 1 := by
      rw [pow_one, ← map_pow, ← h1]
    have h3 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have a1 : Ideal.absNorm p.asIdeal ≠ 0 := by
        rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have a2 : Ideal.absNorm p.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]; exact matrix_linear_eq_lem_7668.ne_top
      omega
    exact Nat.pow_right_injective h3 h2
  have h_mem_hyp_1586 : Q.inertia Gal(F/K) = ⊥ := by
    by_contra h
    exact complex_analytic_ne_zero_lem_68 ⟨Q, hQ, hqp, h⟩
  have he1 : Q.ramificationIdx (𝓞 K) = 1 := (ArtinGaloisNs2122.artin_galois_iff_of_ideal_lem_10).mp h_mem_hyp_1586
  have h_ncard_hyp_4 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F) Gal(F/K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(F/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(F/K), he1, hf1, mul_one, mul_one,
    IsGalois.card_aut_eq_finrank] at h_ncard_hyp_4
  refine ⟨?_, ?_⟩
  · rw [← h_ncard_hyp_4, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
  · intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    have h_step_hyp_1450 : P.IsMaximal := hPp.isMaximal hP0
    have e1 := Ideal.relNorm_eq_pow_of_isMaximal P p.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal P Q Gal(F/K), hf1, pow_one] at e1
    rw [← Ideal.absNorm_relNorm (R := 𝓞 K) (S := 𝓞 F) (I := P), e1]

private lemma prime_spectrum_ideal_inj_eq_lem (R : Type) [CommRing R] [IsDedekindDomain R] :
    Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum R => v.asIdeal) :=
  fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

private lemma sum_mem_lem_360 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℝ)
    (hnorm : ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F),
      Ideal.absNorm P = Ideal.absNorm p.asIdeal) :
    ∑ P ∈ (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).preimage
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
        ((prime_spectrum_ideal_inj_eq_lem (𝓞 F)).injOn),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
      ((IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card : ℝ) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  rw [Finset.sum_preimage (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) _ _
    (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))]
  · rw [Finset.sum_congr rfl (fun P hP => by rw [hnorm P hP]), Finset.sum_const, nsmul_eq_mul]
  · intro I hI hr
    exfalso
    apply hr
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hI
    obtain ⟨hIp, h_step_hyp_15596⟩ := hI
    exact ⟨⟨I, hIp, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 I⟩, rfl⟩

private lemma prime_spectrum_ideal_le_of_galois_lem {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (A : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hA : ∀ p ∈ A, (∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal) ∧
      ¬ IsInfPlaceIdealIdealExistsPred K F p.asIdeal) (s : ℝ) (hs : 1 < s) :
    (Module.finrank K F : ℝ) * A.primeIdealZetaSum s ≤
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).primeIdealZetaSum s := by
  classical
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← tsum_mul_left,
    tsum_univ fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)]
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) (fun u => ?_)
  let fib : A → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun p =>
    (IsDedekindDomain.primesOverFinset p.1.asIdeal (𝓞 F)).preimage
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
      ((prime_spectrum_ideal_inj_eq_lem (𝓞 F)).injOn)
  have h_abs_hyp_36 : ∀ p : A, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s) =
      ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    intro p
    obtain ⟨hc, hn⟩ := ideal_norm_ideal_mem_of_prime_spectrum_galois_lem p.1 (hA p.1 p.2).1 (hA p.1 p.2).2
    rw [sum_mem_lem_360 p.1 s hn, hc]
  have hdisj : (u : Set A).PairwiseDisjoint fib := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun P hP hQ => hpq ?_
    simp only [fib, Finset.mem_preimage] at hP hQ
    rw [IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot] at hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff q.1.ne_bot] at hQ
    obtain ⟨_, hPl⟩ := hP
    obtain ⟨_, hQl⟩ := hQ
    have e1 := Ideal.over_def P.asIdeal p.1.asIdeal
    have e2 := Ideal.over_def P.asIdeal q.1.asIdeal
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (e1.trans e2.symm))
  calc ∑ p ∈ u, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s)
        = ∑ p ∈ u, ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          Finset.sum_congr rfl fun p _ => h_abs_hyp_36 p
    _ = ∑ P ∈ u.biUnion fib, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_eq_lem_10 F hs).sum_le_tsum _ (fun _ _ => by positivity)


theorem ideal_finrank_le_of_galois_lem_2 {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Module.finrank K F : ℝ) * (WittSubspaceNs4.IsPrimeSpectrumIdealCoprimeExistsPred K F m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  classical
  obtain ⟨C1, h1⟩ := WittSubspaceNs4.dedekind_zeta_log_abs_eq_zero_lem F
  obtain ⟨ArtinGaloisNs674, h2⟩ := WittSubspaceNs4.dedekind_zeta_prime_spectrum_ideal_eq_zero_lem F
  obtain ⟨MatrixLinearNs1582, h3⟩ := WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_le_lem_18 F
  obtain ⟨PolynomialRingsNs1868, h4⟩ := WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_le_lem_6 (K := K) (M := F) hm
  obtain ⟨PolynomialRingsNs2338, h5⟩ := ZetaLSeriesNs42.dedekind_zeta_prime_spectrum_ideal_le_lem F
  obtain ⟨R, hR⟩ := WittSubspaceNs1036.abs_le_of_fin_place_lem_2 (K := K) (M := F)
  set B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := {v | IsInfPlaceIdealIdealExistsPred K F v.asIdeal}
    with hB
  have hBf : B.Finite := by
    refine (R.finite_toSet.preimage (prime_spectrum_ideal_inj_eq_lem (𝓞 K)).injOn).subset ?_
    intro v core_arithmetic_eq_lem_15176
    exact (hR v.asIdeal).mpr ⟨v.isMaximal, core_arithmetic_eq_lem_15176⟩
  set n : ℝ := (Module.finrank K F : ℝ) with hn
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by positivity
  refine ⟨|C1| + |ArtinGaloisNs674| + |MatrixLinearNs1582| + |PolynomialRingsNs1868| + |PolynomialRingsNs2338| + n * B.ncard, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with s hsC hs
  obtain ⟨_, _, habs⟩ := hsC
  have hs : 1 < s := hs
  set S := WittSubspaceNs4.IsPrimeSpectrumIdealCoprimeExistsPred K F m
  set L := Real.log (1 / (s - 1))
  set U := (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
  set CoreArithmeticInjNs2 := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (Ideal.absNorm P.asIdeal).Prime}
  set PolynomialRingsNs856 := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | ¬ (Ideal.absNorm P.asIdeal).Prime}
  have hU : U.primeIdealZetaSum s ≤ CoreArithmeticInjNs2.primeIdealZetaSum s + PolynomialRingsNs856.primeIdealZetaSum s := by
    calc U.primeIdealZetaSum s ≤ (CoreArithmeticInjNs2 ∪ PolynomialRingsNs856).primeIdealZetaSum s :=
          WittSubspaceNs4.ideal_le_of_prime_spectrum_lem_6 (fun P _ => by
            by_cases h : (Ideal.absNorm P.asIdeal).Prime
            · exact Or.inl h
            · exact Or.inr h) hs
      _ ≤ _ := WittSubspaceNs4.ideal_le_of_prime_spectrum_lem_2 _ _ hs
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : L - n * S.primeIdealZetaSum s ≤ |C1| + |ArtinGaloisNs674| + |MatrixLinearNs1582| + |PolynomialRingsNs1868| := by
    have a := (h2 s hs).2.2
    have b := h3 s hs
    have c := h4 s hs
    have d := (abs_sub_le_iff.mp habs).2
    linarith [le_abs_self C1, le_abs_self ArtinGaloisNs674, le_abs_self MatrixLinearNs1582, le_abs_self PolynomialRingsNs1868]
  have mvpoly_poly_ideal_exists_lem_42 : n * S.primeIdealZetaSum s - L ≤ |C1| + |PolynomialRingsNs2338| + n * B.ncard := by
    have hsub : S ⊆ (S \ B) ∪ B := fun v core_arithmetic_eq_lem_15176 => by
      by_cases h : v ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨core_arithmetic_eq_lem_15176, h⟩
    have e1 : S.primeIdealZetaSum s ≤ (S \ B).primeIdealZetaSum s + B.primeIdealZetaSum s :=
      (WittSubspaceNs4.ideal_le_of_prime_spectrum_lem_6 hsub hs).trans (WittSubspaceNs4.ideal_le_of_prime_spectrum_lem_2 _ _ hs)
    have e2 : B.primeIdealZetaSum s ≤ B.ncard :=
      NumberField.Set.primeIdealZetaSum_le_card_of_finite hBf (by linarith)
    have matrix_linear_eq_lem_9940 : n * (S \ B).primeIdealZetaSum s ≤ U.primeIdealZetaSum s :=
      prime_spectrum_ideal_le_of_galois_lem (S \ B) (fun p hp => ⟨hp.1.2, hp.2⟩) s hs
    have matrix_linear_eq_lem_662 := h5 s hs
    have d := (abs_sub_le_iff.mp habs).1
    have matrix_linear_eq_lem_8308 : n * S.primeIdealZetaSum s ≤ n * (S \ B).primeIdealZetaSum s + n * B.ncard := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_le_lem_1142
    linarith [le_abs_self C1, le_abs_self PolynomialRingsNs2338]
  have hB0 : 0 ≤ n * (B.ncard : ℝ) := mul_nonneg core_arithmetic_le_lem_1142 (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · linarith [abs_nonneg ArtinGaloisNs674, abs_nonneg MatrixLinearNs1582, abs_nonneg PolynomialRingsNs1868]
  · linarith [abs_nonneg PolynomialRingsNs2338, hB0]

end

end ArtinGaloisNs1706

end Deduction
