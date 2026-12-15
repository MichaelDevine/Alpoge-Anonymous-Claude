module

public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998
public import Proofs.WittSubspace.AbelianHeightsNs152Iff328
public import Proofs.WittSubspace.AbelianHeightsNs152FinPlaceIdeal
public import Proofs.CoreArithmetic.AbelianHeightsNs152CoreArithmeticIff
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumMem

@[expose] public section

noncomputable section

namespace Corollaries

namespace AbelianHeightsNs462

open NumberField IsDedekindDomain Real Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

theorem val_le_lem_128 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    w.valuation F (n : F) ≤ 1 := by
  have : ((n : 𝓞 F) : F) = (n : F) := by simp
  rw [← this, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

theorem prime_spectrum_ideal_norm_ideal_iff_lem {p : ℕ} (hp : 1 ≤ p) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
    (∀ w, w ∈ S ↔ w.valuation F (p : F) < 1) ∧
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ F * log p := by
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hI : Ideal.span {(p : 𝓞 F)} ≠ 0 := by simpa using hp0
  have hfin := Ideal.finite_factors hI
  have hcast : ((p : 𝓞 F) : F) = (p : F) := by simp
  refine ⟨hfin.toFinset, fun w => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, ← hcast, HeightOneSpectrum.valuation_lt_one_iff_dvd]
    rfl
  · have hdvd : ∏ w ∈ hfin.toFinset, w.asIdeal ∣ Ideal.span {(p : 𝓞 F)} :=
      Finset.prod_dvd_of_coprime
        (fun a _ b _ hab => Ideal.isCoprime_iff_sup_eq.2 (a.isMaximal.coprime_of_ne b.isMaximal
          fun e => hab (HeightOneSpectrum.ext e)))
        fun w hw => hfin.mem_toFinset.1 hw
    have hN := map_dvd Ideal.absNorm hdvd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hN
    have hle := Nat.le_of_dvd (by positivity) hN
    have hpos : ∀ w ∈ hfin.toFinset, ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ≠ 0 := fun w _ => by
      have := HeightOneSpectrum.one_lt_absNorm w
      positivity
    rw [← Real.log_prod hpos, ← Real.log_pow]
    refine Real.log_le_log (Finset.prod_pos fun w hw => lt_of_le_of_ne (by positivity) (hpos w hw).symm) ?_
    exact_mod_cast hle

theorem witt_subspace_le_lem_1132 {x : F} (hx : x ≠ 0) {p : ℕ} (hp : 1 ≤ p) (w : HeightOneSpectrum (𝓞 F))
    (hw : 1 < w.valuation F x) (hdvd : (p : ℤ) ∣ valPrimeSpectrumDef_6 w x) :
    Arithmetic2.AbelianHeightsNs152.logNorm w ≤
      1 / p * (max 0 (-(Arithmetic2.AbelianHeightsNs152.valPrimeSpectrumDef_6 w x : ℝ)) * Arithmetic2.AbelianHeightsNs152.logNorm w) := by
  have h_step_hyp_30152 : valPrimeSpectrumDef_6 w x < 0 := by
    have h1 := ((Arithmetic2.AbelianHeightsNs152.val_ne_zero_lem_82 F w x hx).1).not
    push Not at h1
    exact h1.1 hw
  have hN : 0 ≤ Arithmetic2.AbelianHeightsNs152.logNorm w :=
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le)
  obtain ⟨k, hk⟩ := hdvd
  have hk' : k ≤ -1 := by
    by_contra hc
    push Not at hc
    have : (0 : ℤ) ≤ (p : ℤ) * k := mul_nonneg (by positivity) (by omega)
    omega
  have h_le_hyp_14824 : (Arithmetic2.AbelianHeightsNs152.valPrimeSpectrumDef_6 w x : ℝ) = (p : ℝ) * k := by
    change ((valPrimeSpectrumDef_6 w x : ℤ) : ℝ) = _
    rw [hk]
    push_cast
    ring
  have h_eq_hyp_7056 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h_le_hyp_14672 : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
  rw [h_le_hyp_14824]
  have hmax : max 0 (-((p : ℝ) * k)) = (p : ℝ) * (-k) := by
    rw [max_eq_right (by nlinarith)]
    ring
  rw [hmax, ← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]
  nlinarith

theorem abelian_heights_le_of_prime_spectrum_val_lem_14 (x : F) {p : ℕ} (hp : 1 ≤ p)
    (h : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F x → w.valuation F (p : F) = 1 →
      (p : ℤ) ∣ valPrimeSpectrumDef_6 w x) :
    IsPrimeSpectrumIdealNormIdealLtPred2 x ≤ 1 / p * ht x + log p := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_log_le_hyp_966 : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp)
  have h_eq_hyp_7622 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) hd.le
  by_cases hx : x = 0
  · subst hx
    have : IsPrimeSpectrumIdealNormIdealLtPred2 (0 : F) = 0 := by simp [IsPrimeSpectrumIdealNormIdealLtPred2]
    rw [this]
    positivity
  obtain ⟨S, hS, hprime⟩ := prime_spectrum_ideal_norm_ideal_iff_lem (F := F) hp
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun w =>
    max 0 (-(Arithmetic2.AbelianHeightsNs152.valPrimeSpectrumDef_6 w x : ℝ)) * Arithmetic2.AbelianHeightsNs152.logNorm w with hg
  have hQ : {w : HeightOneSpectrum (𝓞 F) | 1 < w.valuation F x}.Finite := by
    refine (Arithmetic2.AbelianHeightsNs152.prime_spectrum_eq_lem_6 F x hx).subset fun w hw => ?_
    intro h0
    have := ((Arithmetic2.AbelianHeightsNs152.val_ne_zero_lem_82 F w x hx).2.1).2 h0
    simp only [Set.mem_ofPred_eq] at hw
    rw [this] at hw
    exact lt_irrefl _ hw
  have hsupp : Function.support g ⊆ hQ.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [Function.mem_support] at hw
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ Arithmetic2.AbelianHeightsNs152.valPrimeSpectrumDef_6 w x := ((Arithmetic2.AbelianHeightsNs152.val_ne_zero_lem_82 F w x hx).1).1 hc
    apply hw
    simp only [hg]
    rw [max_eq_left (by have : (0 : ℝ) ≤ Arithmetic2.AbelianHeightsNs152.valPrimeSpectrumDef_6 w x := by exact_mod_cast h0
                        linarith), zero_mul]
  have h_sum_le_hyp_122 : ∑ w ∈ hQ.toFinset, g w ≤ Height.logHeight₁ x := by
    rw [← finsum_eq_sum_of_support_subset g hsupp]
    exact Arithmetic2.AbelianHeightsNs152.prime_spectrum_fin_place_log_height_eq_zero_lem Arithmetic2.AbelianHeightsNs152.witt_subspace_le_lem_448 F x
  have matrix_linear_exists_lem_288 : ∀ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) ≤
      (if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) + 1 / p * g w := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    have h_step_hyp_46626 : 0 ≤ g w := mul_nonneg (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le))
    by_cases h_step_hyp_60128 : w ∈ S
    · simp only [h_step_hyp_60128, ↓reduceIte]
      have : 0 ≤ 1 / (p : ℝ) * g w := mul_nonneg (by positivity) h_step_hyp_46626
      linarith
    · simp only [h_step_hyp_60128, ↓reduceIte, zero_add]
      have hp1 : w.valuation F (p : F) = 1 :=
        le_antisymm (val_le_lem_128 w p) (not_lt.1 fun hlt => h_step_hyp_60128 ((hS w).2 hlt))
      exact witt_subspace_le_lem_1132 hx hp w hw (h w hw hp1)
  have hnum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x),
      log (Ideal.absNorm v.asIdeal)) = ∑ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) :=
    finsum_mem_eq_finite_toFinset_sum _ hQ
  have h_sum_mem_hyp_112 : ∑ w ∈ hQ.toFinset, (if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) ≤
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) := by
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ =>
      Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le)
  have h_le_hyp_7034 : ∑ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) ≤
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + 1 / p * Height.logHeight₁ x := by
    calc _ ≤ ∑ w ∈ hQ.toFinset, ((if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) + 1 / p * g w) :=
          Finset.sum_le_sum matrix_linear_exists_lem_288
      _ = _ + 1 / p * ∑ w ∈ hQ.toFinset, g w := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add h_sum_mem_hyp_112 (mul_le_mul_of_nonneg_left h_sum_le_hyp_122 (by positivity))
  unfold IsPrimeSpectrumIdealNormIdealLtPred2
  rw [hnum, div_le_iff₀ hd]
  unfold ht
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
  nlinarith

end AbelianHeightsNs462

end Corollaries
