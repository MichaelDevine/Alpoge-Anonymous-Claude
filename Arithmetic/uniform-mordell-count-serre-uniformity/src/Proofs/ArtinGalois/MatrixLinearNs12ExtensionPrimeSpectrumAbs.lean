module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module
open scoped Classical

private lemma prime_spectrum_abs_ne_zero_lem {F : Type} [Field F] [NumberField F] (z : F) :
    {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz, valPrimeSpectrumDef_6]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset fun v core_arithmetic_eq_lem_15176 => ?_
  have h1 : v.valuation F z ≠ 1 := fun h1 => core_arithmetic_eq_lem_15176 (by simp [valPrimeSpectrumDef_6, h1])
  have h0 : v.valuation F z ≠ 0 := by simpa using hz
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

private lemma artin_galois_ne_zero_of_prime_spectrum_lem {F : Type} [Field F] [NumberField F] {m k : ℕ} {x : F}
    {v : HeightOneSpectrum (𝓞 F)} (h : primeSpectrumDef_10 m k x v ≠ 0) :
    valPrimeSpectrumDef_6 v x ≠ 0 ∨ valPrimeSpectrumDef_6 v (x - 1728) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold primeSpectrumDef_10 primeSpectrumDef_68
  simp [hc.1, hc.2]

private lemma prime_spectrum_ideal_norm_ideal_eq_lem_4 {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (primeSpectrumDef_10 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
  ((prime_spectrum_abs_ne_zero_lem x).union (prime_spectrum_abs_ne_zero_lem (x - 1728))).subset fun _ core_arithmetic_eq_lem_15176 =>
    artin_galois_ne_zero_of_prime_spectrum_lem (Nat.cast_ne_zero.mp (left_ne_zero_of_mul core_arithmetic_eq_lem_15176))

private lemma val_eq_of_prime_spectrum_lem_10 {F : Type} [Field F] [NumberField F] {m k : ℕ}
    {x : F} {v : HeightOneSpectrum (𝓞 F)} (h : primeSpectrumDef_10 m k x v ≠ 0) : v.valuation F (m : F) = 1 := by
  by_contra hc
  exact h (by simp [primeSpectrumDef_10, hc])

section Extension

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma ideal_val_eq_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : F) :
    w.valuation L (algebraMap F L y) = v.valuation F y := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver L v w y,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]

private lemma artin_galois_eq_of_prime_spectrum_ideal_lem_16 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m k : ℕ) (x : F) :
    primeSpectrumDef_10 m k (algebraMap F L x) w = primeSpectrumDef_10 m k x v := by
  have core_arithmetic_eq_lem_15176 := ideal_val_eq_of_prime_spectrum_lem_2 v w hvw he
  have h1728 : algebraMap F L x - 1728 = algebraMap F L (x - 1728) := by rw [map_sub, map_ofNat]
  have hm : ((m : ℕ) : L) = algebraMap F L (m : F) := by simp
  unfold primeSpectrumDef_10 valPrimeSpectrumDef_6
  rw [h1728, hm, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]

omit [NumberField F] [NumberField L] in
private lemma prime_spectrum_ideal_abs_eq_lem_4 (v : HeightOneSpectrum (𝓞 F)) :
    Set.BijOn (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal)
      {w | w.asIdeal.under (𝓞 F) = v.asIdeal} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨fun w hw => ⟨w.isPrime, ⟨(Set.mem_ofPred_eq ▸ hw).symm⟩⟩,
    fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h, fun P hP => ?_⟩
  obtain ⟨hPp, hPl⟩ := hP
  exact ⟨⟨P, hPp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPl.over.symm, rfl⟩

private lemma prime_spectrum_ideal_abs_eq_lem (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.primesOver (𝓞 L)).Finite := by
  rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot]
  exact Finset.finite_toSet _

private lemma abs_eq_lem_320 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  have h := prime_spectrum_ideal_abs_eq_lem_4 (L := L) v
  exact Set.Finite.of_finite_image (h.image_eq ▸ prime_spectrum_ideal_abs_eq_lem v) h.injOn

private lemma prime_spectrum_ideal_finrank_mem_lem (v : HeightOneSpectrum (𝓞 F))
    (he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) = finrank F L := by
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := (prime_spectrum_ideal_abs_eq_lem v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hsum
  have h_abs_hyp_36 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) =
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
    intro w hw
    rw [he w hw, one_mul]
  rw [finsum_mem_eq_of_bijOn
      (g := fun P : Ideal (𝓞 L) => ((P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) : ℝ))
      _ (prime_spectrum_ideal_abs_eq_lem_4 v) h_abs_hyp_36, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Nat.cast_sum,
    hsum]

private lemma prime_spectrum_ideal_norm_ideal_mem_lem_2 (m k : ℕ) (x : F)
    (hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hg : primeSpectrumDef_10 m k x v ≠ 0) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (primeSpectrumDef_10 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank F L * ((primeSpectrumDef_10 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hm := val_eq_of_prime_spectrum_lem_10 hg
  have he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w hw => hunr v w hw hm
  have h_abs_hyp_36 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (primeSpectrumDef_10 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        ((primeSpectrumDef_10 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) * (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) := by
    intro w hw
    have hvw : w.asIdeal.under (𝓞 F) = v.asIdeal := hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
    rw [artin_galois_eq_of_prime_spectrum_ideal_lem_16 v w hvw (he w hvw), ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.cast_pow, Real.log_pow]
    ring
  rw [finsum_mem_congr rfl h_abs_hyp_36, ← mul_finsum_mem, prime_spectrum_ideal_finrank_mem_lem v he]
  ring

end Extension

theorem prime_spectrum_eq_lem_2 : PrimeSpectrumIdealNormIdealStruct38 := by
  intro F L _ _ _ _ _ x m k hunr
  set convexMeasureDef_136 : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => (primeSpectrumDef_10 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal) with h_step_hyp_11784
  set artinGaloisDef_1034 : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => (primeSpectrumDef_10 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) with h_step_hyp_20134
  have hsF : (Function.support convexMeasureDef_136).Finite := prime_spectrum_ideal_norm_ideal_eq_lem_4 m k x
  have hsL : (Function.support artinGaloisDef_1034).Finite := prime_spectrum_ideal_norm_ideal_eq_lem_4 m k (algebraMap F L x)
  have h_le_hyp_14836 : ∀ w, 0 ≤ artinGaloisDef_1034 w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hdisj : (Function.support convexMeasureDef_136).PairwiseDisjoint
      fun v => {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal} := by
    intro v₁ _ v₂ _ coeff_ne_zero_of_val_lem
    refine Set.disjoint_left.mpr fun w h₁ h₂ => coeff_ne_zero_of_val_lem (HeightOneSpectrum.ext ?_)
    have e₁ : w.asIdeal.under (𝓞 F) = v₁.asIdeal := h₁
    have e₂ : w.asIdeal.under (𝓞 F) = v₂.asIdeal := h₂
    exact e₁.symm.trans e₂
  have key : (finrank F L : ℝ) * ∑ᶠ v, convexMeasureDef_136 v ≤ ∑ᶠ w, artinGaloisDef_1034 w := by
    calc (finrank F L : ℝ) * ∑ᶠ v, convexMeasureDef_136 v = ∑ᶠ v ∈ Function.support convexMeasureDef_136, (finrank F L : ℝ) * convexMeasureDef_136 v := by
          rw [← finsum_mem_support, mul_finsum_mem]
      _ = ∑ᶠ v ∈ Function.support convexMeasureDef_136, ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, artinGaloisDef_1034 w := by
          refine finsum_mem_congr rfl fun v core_arithmetic_eq_lem_15176 => (prime_spectrum_ideal_norm_ideal_mem_lem_2 m k x hunr v ?_).symm
          exact fun h => core_arithmetic_eq_lem_15176 (by simp [h_step_hyp_11784, h])
      _ = ∑ᶠ w ∈ ⋃ v ∈ Function.support convexMeasureDef_136, {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, artinGaloisDef_1034 w :=
          (finsum_mem_biUnion hdisj hsF fun v _ => abs_eq_lem_320 v).symm
      _ ≤ ∑ᶠ w, artinGaloisDef_1034 w := by
          rw [finsum_mem_def]
          exact finsum_le_finsum (hsL.subset fun w hw => (Set.indicator_apply_ne_zero.mp hw).2) hsL
            (Set.indicator_le_self' fun w _ => h_le_hyp_14836 w)
  have hd : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have prop_fld_480 : (0 : ℝ) < finrank F L := by exact_mod_cast Module.finrank_pos
  rw [hd, div_le_div_iff₀ hF (mul_pos hF prop_fld_480)]
  calc (∑ᶠ v, convexMeasureDef_136 v) * (finrank ℚ F * finrank F L) = (finrank F L * ∑ᶠ v, convexMeasureDef_136 v) * finrank ℚ F := by ring
    _ ≤ (∑ᶠ w, artinGaloisDef_1034 w) * finrank ℚ F := mul_le_mul_of_nonneg_right key hF.le

end Arithmetic2.Variants.MatrixLinearNs12
