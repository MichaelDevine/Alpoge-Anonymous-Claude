import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.AbelianHeights.GLogHeightFinrank
import Proofs.AbelianHeights.ArtinGaloisNs1436AbAbelianHeightsNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G.ArtinGaloisNs1436

open AbelianHeightsNs446 AbelianHeightsNs446.G NumberField IsDedekindDomain IntermediateField

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_56 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le

theorem artin_galois_ne_zero_lem_718 : G.PrimeSpectrumIdealNormIdealStruct18 := by
  intro F _ _ t h0 h1
  classical
  have h_eq_hyp_8490 : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have log_supp_eq_of_matrix_lem : ∀ x : F, x ≠ 0 → {w : HeightOneSpectrum (𝓞 F) | w.valuation F x ≠ 1}.Finite := by
    intro x hx
    have h2 : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
    refine (h2.image FinitePlace.maximalIdeal).subset ?_
    intro w hw
    refine ⟨FinitePlace.mk w, ?_, FinitePlace.maximalIdeal_mk w⟩
    simp only [Function.mem_mulSupport, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    intro h
    exact hw ((prime_spectrum_val_iff_lem_6 w x).1 h)
  have hfin : {w : HeightOneSpectrum (𝓞 F) | w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1}.Finite :=
    (log_supp_eq_of_matrix_lem t h0).union (log_supp_eq_of_matrix_lem _ h_eq_hyp_8490)
  have hS : ∀ w, w ∈ hfin.toFinset ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1) := fun w => by simp
  have h_integral_hyp_2 : primeSpectrumIdealNormIdealDef_8 F t = ∏ w ∈ hfin.toFinset, (Ideal.absNorm w.asIdeal : ℝ) := by
    unfold primeSpectrumIdealNormIdealDef_8
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · apply Finset.prod_congr rfl
      intro w hw
      rw [if_pos ((hS w).1 hw)]
    · intro w hw
      by_contra hn
      apply (Function.mem_mulSupport.1 hw)
      rw [if_neg (fun h => hn (Finset.mem_coe.2 ((hS w).2 h)))]
  have diff_on_diff_exists_lem_8 : Real.log (primeSpectrumIdealNormIdealDef_8 F t) = ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [h_integral_hyp_2, Real.log_prod]
    intro w _
    have := ideal_norm_ideal_le_of_prime_spectrum_lem_56 w
    linarith
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  refine ⟨?_, hfin.toFinset, hS, ?_⟩
  · unfold finrankLogDef_8
    rw [diff_on_diff_exists_lem_8]
    exact div_nonneg (Finset.sum_nonneg fun w _ => Real.log_nonneg (ideal_norm_ideal_le_of_prime_spectrum_lem_56 w)) hd.le
  · unfold finrankLogDef_8
    rw [diff_on_diff_exists_lem_8]

theorem ideal_prod_mem_lem_4 : G.PrimeSpectrumIdealNormIdealStruct10 := by
  intro F _ _ m hm S hS
  classical
  have hdvd : ∏ w ∈ S, w.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    have := Finset.prod_primes_dvd (s := S.image (fun w => w.asIdeal)) (Ideal.span {(m : 𝓞 F)})
      (by
        intro a ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
        exact w.prime)
      (by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
        exact Ideal.dvd_span_singleton.2 (hS w hw))
    rwa [Finset.prod_image (fun a _ b _ h => HeightOneSpectrum.ext h)] at this
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h2
  have h3 : ∏ w ∈ S, Ideal.absNorm w.asIdeal ≤ m ^ Module.finrank ℚ F := Nat.le_of_dvd (by positivity) h2
  have h4 : ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ≤ (m : ℝ) ^ Module.finrank ℚ F := by exact_mod_cast h3
  have h5 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.prod_pos fun w _ => lt_of_lt_of_le one_pos (ideal_norm_ideal_le_of_prime_spectrum_lem_56 w)
  calc ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) = Real.log (∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ)) := by
        rw [Real.log_prod]
        intro w _
        have := ideal_norm_ideal_le_of_prime_spectrum_lem_56 w
        linarith
    _ ≤ Real.log ((m : ℝ) ^ Module.finrank ℚ F) := Real.log_le_log h5 h4
    _ = (Module.finrank ℚ F : ℝ) * Real.log m := by rw [Real.log_pow]


theorem artin_galois_ne_zero_lem_872 : G.PrimeSpectrumStruct26 := by
  intro E F _ _ _ _ φ w polynomial_rings_lt_lem_158 c hc hφ y q T ⟨hy, hq, ht, hT⟩
  have hc0 : c ≠ 0 := hc.ne'
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (φ x) ≤ 1 → Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 x ≤ 1 := by
    intro x hx
    rw [hφ] at hx
    exact (pow_le_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 hx
  refine ⟨fun i => (prime_spectrum_ideal_norm_ideal_iff_lem_2 _ _).1 (witt_subspace_le_of_fin_place_ideal_lem_2 _ ((prime_spectrum_ideal_norm_ideal_iff_lem_2 _ _).2 (hy i))),
    fun i => (prime_spectrum_ideal_norm_ideal_iff_lem_2 _ _).1 (witt_subspace_le_of_fin_place_ideal_lem_2 _ ((prime_spectrum_ideal_norm_ideal_iff_lem_2 _ _).2 (hq i))), ?_, ?_⟩
  · have : Core.primeSpectrumPrimeSpectrumDef_4 w (φ (q 0 - y 0)) < 1 := by simpa using ht
    rw [hφ] at this
    exact (pow_lt_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hc0).1 this
  · intro i hi
    have h := hT i hi
    have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
        φ (MvPolynomial.aeval y P) := by
      intro P
      have := MvPolynomial.map_aeval (R := ℤ) y φ P
      rw [this, MvPolynomial.aeval_def]
      congr 1
      exact Subsingleton.elim _ _
    have e2 : ((T.factorial : F) * (φ (q i) - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval (fun i => φ (y i)) ((D ℤ)^[j] (MvPolynomial.X i)) * (φ (q 0) - φ (y 0)) ^ j / (j.factorial : F))) =
        φ ((T.factorial : E) * (q i - ∑ j ∈ Finset.range T,
          MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) * (q 0 - y 0) ^ j / (j.factorial : E))) := by
      simp only [e1, map_mul, map_sub, map_sum, map_div₀, map_pow, map_natCast]
    rw [e2, ← map_sub, hφ, hφ, ← pow_mul, mul_comm c T, pow_mul] at h
    exact (pow_le_pow_iff_left₀ (AbsoluteValue.nonneg _ _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc0).1 h

theorem mvpoly_poly_eq_lem_716 : G.AbelianHeightsStruct142 := by
  intro E F _ _ _ _ φ y M
  have e1 : ∀ P : MvPolynomial (Fin 5) ℤ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℤ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  have e2 : ∀ P : MvPolynomial (Fin 5) ℚ, MvPolynomial.aeval (fun i => φ (y i)) P =
      φ (MvPolynomial.aeval y P) := by
    intro P
    have := MvPolynomial.map_aeval (R := ℚ) y φ P
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  constructor
  · unfold CoreArithmeticNs3170
    rw [e1, e1, map_eq_zero, map_ne_zero]
  · unfold Core.MatrixLinearNs1300
    simp only [e2, map_eq_zero]



end AbelianHeightsNs446.G.ArtinGaloisNs1436

namespace AbelianHeightsNs446.G

theorem artin_galois_eq_lem_6640 : PrimeSpectrumIdealNormIdealStruct18 := ArtinGaloisNs1436.artin_galois_ne_zero_lem_718

theorem artin_galois_eq_lem_4464 : PrimeSpectrumIdealNormIdealStruct10 := ArtinGaloisNs1436.ideal_prod_mem_lem_4

theorem artin_galois_eq_lem_4018 : PrimeSpectrumStruct26 := ArtinGaloisNs1436.artin_galois_ne_zero_lem_872

theorem artin_galois_eq_lem_9416 : AbelianHeightsStruct142 := ArtinGaloisNs1436.mvpoly_poly_eq_lem_716

end AbelianHeightsNs446.G
