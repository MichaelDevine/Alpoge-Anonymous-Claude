module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealCardMem
public import Proofs.ArtinGalois.ArtinGaloisNs1190IdealNormIdeal
public import Proofs.CoreArithmetic.ArtinGaloisNs1190NormProdLe
public import Proofs.ArtinGalois.ArtinGaloisNs1190ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1190ArtinGalois648
public import Proofs.AbelianHeights.ArtinGaloisNs1190IdealNormIdeal
public import Proofs.ArtinGalois.ArtinGaloisNs1190ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1190ArtinGaloisEqPart2

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open NumberField IsDedekindDomain

open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace ArtinGaloisNs1190

theorem prime_spectrum_ideal_norm_ideal_dvd_lem (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        sumPrimeSpectrumDef (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * sumGaloisDef σ s) := by
  set F : ℕ × ℕ → ℂ := fun pj => ∑ σ, φ σ * IsLogPrimeSumLePred (AnalyticZeroFree.idealDiscrPrimeDef M) σ s pj with h_step_hyp_33128
  have hF : HasSum F (∑ σ, φ σ * sumGaloisDef σ s) :=
    hasSum_sum fun σ _ => (artin_galois_prop_lem_1742 σ hs).hasSum.mul_left (φ σ)
  set e : HeightOneSpectrum (𝓞 ℚ) × ℕ → ℕ × ℕ :=
    fun vj => (Ideal.absNorm vj.1.asIdeal, vj.2 + 1) with h_step_hyp_48986
  have he : Function.Injective e := by
    rintro ⟨v, j⟩ ⟨w, k⟩ h
    simp only [h_step_hyp_48986, Prod.mk.injEq] at h
    exact Prod.ext (prime_spectrum_ideal_norm_eq_of_inj_lem h.1) (by simpa using h.2)
  have witt_subspace_eq_zero_lem_174 : ∀ x ∉ Set.range e, F x = 0 := by
    rintro ⟨p, j⟩ hx
    have hnot : ¬ (p.Prime ∧ 1 ≤ j) := by
      rintro ⟨hp, hj⟩
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := prime_spectrum_ideal_norm_eq_of_prime_lem hp
      exact hx ⟨(v, j - 1), Prod.ext core_arithmetic_eq_lem_15176 (by simp only [h_step_hyp_48986]; omega)⟩
    simp only [h_step_hyp_33128, IsLogPrimeSumLePred, hnot, if_false, mul_zero, Finset.sum_const_zero]
  have h2 := (he.hasSum_iff witt_subspace_eq_zero_lem_174).mpr hF
  convert h2 using 1
  funext ⟨v, j⟩
  have hp := ideal_norm_ideal_eq_of_prime_spectrum_lem_20 v
  simp only [Function.comp, h_step_hyp_33128, h_step_hyp_48986, IsLogPrimeSumLePred, hp, true_and, le_add_iff_nonneg_left,
    zero_le, if_true]
  push_cast
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M
  · simp [hd, AnalyticZeroFree.idealDiscrPrimeDef]
  · rw [if_pos hd, ← ideal_norm_ideal_eq_of_prime_spectrum_lem_2 φ v hd (j + 1) (by omega), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem prime_spectrum_ideal_norm_lt_of_diff_norm_lem (hR : InfPlaceGaloisIdealStruct) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          sumPrimeSpectrumDef (K := ℚ) (artinGaloisDef_1276 H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨c, hc, -⟩ := hR (IntermediateField.fixedField H) M (artinGaloisDef_1294 H ψ)
  have hrc : IsIdealGaloisMemPred (artinGaloisDef_1294 H ψ) c := hc
  set B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M} with h_step_hyp_21066
  have hB : B.Finite := prime_spectrum_ideal_norm_ideal_dvd_lem_2 M
  set T := (abs_finite_lem_12 (K := IntermediateField.fixedField H) hB).toFinset with hT
  have hN : ∀ w ∈ T, 2 ≤ Ideal.absNorm w.asIdeal := fun w _ => ideal_norm_ideal_le_of_fin_place_lem_14 w
  have ha : ∀ w ∈ T, ‖c.toFun w.asIdeal‖ ≤ 1 := fun w _ => c.norm_le_one _
  set E₀ := IsNormProdLePred2 T (fun w => Ideal.absNorm w.asIdeal) (fun w => c.toFun w.asIdeal) with h_step_hyp_40588
  refine ⟨E₀, diff_mem_lem_6 _ _ _ hN, fun s hs => core_arithmetic_ne_zero_of_norm_lem_4 _ _ _ hN ha hs,
    norm_le_lem_804 _ _ _ hN ha, norm_le_lem_754 _ _ _ hN ha, fun s hs => ?_⟩
  have h1 := has_sum_deriv_eq_of_norm_lem T (fun w => Ideal.absNorm w.asIdeal)
    (fun w => c.toFun w.asIdeal) hN ha (s := s) (by linarith)
  rw [artin_galois_eq_lem_906 H ψ]
  convert artin_galois_prop_of_prime_spectrum_galois_lem_6 (fun g => (artinGaloisDef_1294 H ψ g : ℂ)) B (s := s)
    (t := deriv E₀ s / E₀ s) ?_ using 1
  · funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
    · have h' : vj.1 ∈ B := h
      rw [if_pos h, if_pos h']
    · have h' : vj.1 ∉ B := h
      rw [if_neg h, if_neg h']
  have hinj : Function.Injective
      (fun polynomialRingsDef_892 : T × ℕ => ((polynomialRingsDef_892.1 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))), polynomialRingsDef_892.2)) := by
    rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨w', hw'⟩, j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨w, j⟩ hx
    rw [if_neg]
    intro hw
    exact hx ⟨(⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩, j), rfl⟩
  · convert h1 using 1
    funext ⟨⟨w, hw⟩, j⟩
    have hw' : ∃ v ∈ B, Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (IntermediateField.fixedField H)))
        w.asIdeal = v.asIdeal := by
      have hw₁ := hw
      rw [hT, Set.Finite.mem_toFinset] at hw₁
      exact hw₁
    simp only [Function.comp]
    rw [if_pos hw', ideal_eq_of_prime_spectrum_galois_lem _ c hrc w (j + 1) (by omega)]

end ArtinGaloisNs1190

open ArtinGaloisNs1190 in
theorem deriv_sum_lt_of_diff_norm_lem (hR : InfPlaceGaloisIdealStruct) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, artinGaloisDef_1276 H ψ σ * sumGaloisDef σ s =
        -deriv (repSumDef (artinGaloisDef_1276 H ψ)) s - deriv E s / E s := by
  obtain ⟨E, hE, h_step_hyp_4904, h_mem_hyp_680, h_step_hyp_4898, h_step_hyp_53932⟩ := prime_spectrum_ideal_norm_lt_of_diff_norm_lem hR H ψ
  refine ⟨E, hE, h_step_hyp_4904, h_mem_hyp_680, h_step_hyp_4898, fun s hs => ?_⟩
  have hsum := (prime_spectrum_ideal_norm_ideal_dvd_lem (artinGaloisDef_1276 H ψ) hs).add (h_step_hyp_53932 s hs)
  have h_step_hyp_31388 : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      sumPrimeSpectrumDef (K := ℚ) (artinGaloisDef_1276 H ψ) vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      (∑ σ, artinGaloisDef_1276 H ψ σ * sumGaloisDef σ s + deriv E s / E s) := by
    convert hsum using 1
    funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [h]
  rw [(prime_spectrum_ideal_norm_ideal_prop_lem (artinGaloisDef_1276 H ψ) hs).deriv, h_step_hyp_31388.tsum_eq]
  ring

theorem artin_galois_eq_lem_9432 (σ τ : Gal(M/ℚ)) (s : ℂ) :
    sumGaloisDef (τ * σ * τ⁻¹) s = sumGaloisDef σ s := by
  unfold sumGaloisDef
  congr 1
  funext pj
  unfold IsLogPrimeSumLePred
  split_ifs with h
  · congr 3
    refine Finset.sum_bij' (fun c _ => τ⁻¹ * c * τ) (fun c _ => τ * c * τ⁻¹)
      (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by group) (fun c _ => by group)
      (fun c _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have deriv_coeff_nat_deg_le_lem_6 : (τ⁻¹ * c * τ) ^ pj.2 = τ⁻¹ * c ^ pj.2 * τ := by
        simpa using conj_pow (a := τ⁻¹) (b := c) (i := pj.2)
      rw [deriv_coeff_nat_deg_le_lem_6, hc]
      group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [conj_pow, hc]
    · rw [← ArtinGaloisNs1190.artin_galois_eq_lem_1554 (τ⁻¹ * c * τ) τ]
      congr 1
      group
  · rfl

end ArtinDedekindLSeries.CoreArithmeticNs70
