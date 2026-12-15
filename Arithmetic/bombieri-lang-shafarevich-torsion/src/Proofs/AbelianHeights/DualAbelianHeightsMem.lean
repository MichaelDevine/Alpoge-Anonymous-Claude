module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.AbelianHeights.NeronMatrixLinearEq

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open NumberField IsDedekindDomain Module Neron
open scoped nonZeroDivisors

namespace AbelianHeightsNs360

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']

theorem abelian_heights_mem_of_prime_spectrum_ideal_lem {T : FractionalIdeal (𝓞 L')⁰ L'} (hT : T ≠ 0) {x : L'}
    (h : ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' x ≤ w.valuation L' z) : x ∈ T := by
  have key : ∀ u ∈ T⁻¹, x * u ∈ (1 : FractionalIdeal (𝓞 L')⁰ L') := by
    intro u hu
    have zmodDef_48 : ∀ w : HeightOneSpectrum (𝓞 L'), w.valuation L' (x * u) ≤ 1 := by
      intro w
      obtain ⟨z, hz, hxz⟩ := h w
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff hT).mp hu z hz)
      calc w.valuation L' (x * u) = w.valuation L' x * w.valuation L' u := map_mul _ _ _
        _ ≤ w.valuation L' z * w.valuation L' u := by gcongr
        _ = w.valuation L' (u * z) := by rw [map_mul, mul_comm]
        _ ≤ 1 := hr ▸ w.valuation_le_one r
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L') L' _ zmodDef_48
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, hr⟩
  have hle : FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro i hi u hu
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨r', hr'⟩ := (FractionalIdeal.mem_one_iff _).mp (key u hu)
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r * r', by rw [smul_mul_assoc, ← hr', Algebra.smul_def, map_mul]⟩
  have h_step_hyp_16180 : FractionalIdeal.spanSingleton (𝓞 L')⁰ x ≤ T :=
    calc FractionalIdeal.spanSingleton (𝓞 L')⁰ x = FractionalIdeal.spanSingleton (𝓞 L')⁰ x * T⁻¹ * T := by
          rw [mul_assoc, inv_mul_cancel₀ hT, mul_one]
      _ ≤ 1 * T := by gcongr
      _ = T := one_mul T
  exact FractionalIdeal.spanSingleton_le_iff_mem.mp h_step_hyp_16180

theorem abelian_heights_le_of_prime_spectrum_ideal_lem {I T : FractionalIdeal (𝓞 L')⁰ L'} (hT : T ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ c ∈ I, ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' c ^ n ≤ w.valuation L' z) :
    I ^ n ≤ T := by
  have step : ∀ k, ∀ x ∈ I ^ k, ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T,
      w.valuation L' x ^ n ≤ w.valuation L' z ^ k := by
    intro k
    induction k with
    | zero =>
      intro x hx w
      rw [pow_zero] at hx
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hx
      exact ⟨0, (T : Submodule (𝓞 L') L').zero_mem, by rw [pow_zero]; exact pow_le_one' (w.valuation_le_one r) n⟩
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      refine FractionalIdeal.mul_induction_on
        (C := fun x => ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ T, w.valuation L' x ^ n ≤ w.valuation L' z ^ (k + 1))
        hx ?_ ?_
      · intro x hx c hc w
        obtain ⟨z₁, hz₁, h₁⟩ := ih x hx w
        obtain ⟨z₂, hz₂, h₂⟩ := h c hc w
        rcases le_total (w.valuation L' z₁) (w.valuation L' z₂) with h12 | h12
        · refine ⟨z₂, hz₂, ?_⟩
          calc w.valuation L' (x * c) ^ n = w.valuation L' x ^ n * w.valuation L' c ^ n := by
                rw [map_mul, mul_pow]
            _ ≤ w.valuation L' z₁ ^ k * w.valuation L' z₂ := mul_le_mul' h₁ h₂
            _ ≤ w.valuation L' z₂ ^ k * w.valuation L' z₂ := by gcongr
            _ = w.valuation L' z₂ ^ (k + 1) := (pow_succ _ _).symm
        · refine ⟨z₁, hz₁, ?_⟩
          calc w.valuation L' (x * c) ^ n = w.valuation L' x ^ n * w.valuation L' c ^ n := by
                rw [map_mul, mul_pow]
            _ ≤ w.valuation L' z₁ ^ k * w.valuation L' z₂ := mul_le_mul' h₁ h₂
            _ ≤ w.valuation L' z₁ ^ k * w.valuation L' z₁ := by gcongr
            _ = w.valuation L' z₁ ^ (k + 1) := (pow_succ _ _).symm
      · intro x y hx hy w
        obtain ⟨z₁, hz₁, h₁⟩ := hx w
        obtain ⟨z₂, hz₂, h₂⟩ := hy w
        rcases le_total (w.valuation L' x) (w.valuation L' y) with hxy | hxy
        · refine ⟨z₂, hz₂, le_trans ?_ h₂⟩
          gcongr
          exact ((w.valuation L').map_add x y).trans (max_le hxy le_rfl)
        · refine ⟨z₁, hz₁, le_trans ?_ h₁⟩
          gcongr
          exact ((w.valuation L').map_add x y).trans (max_le le_rfl hxy)
  intro x hx
  refine abelian_heights_mem_of_prime_spectrum_ideal_lem hT fun w => ?_
  obtain ⟨z, hz, hxz⟩ := step n x hx w
  exact ⟨z, hz, (pow_le_pow_iff_left₀ zero_le' zero_le' hn).mp hxz⟩

variable [Algebra L L']

theorem core_arithmetic_eq_lem_266 {J : FractionalIdeal (𝓞 L)⁰ L} (matrix_eq_zero_lem_168 : J ≠ 0) :
    ∃ J' : FractionalIdeal (𝓞 L')⁰ L', J' ≠ 0 ∧ (∀ d ∈ J, algebraMap L L' d ∈ J') ∧
      ((FractionalIdeal.absNorm J' : ℚ) : ℝ) = ((FractionalIdeal.absNorm J : ℚ) : ℝ) ^ finrank L L' := by
  obtain ⟨a, aI, ha, h_eq_hyp_1068⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haI : aI ≠ ⊥ := by
    rintro rfl
    apply matrix_eq_zero_lem_168
    rw [h_eq_hyp_1068, FractionalIdeal.coeIdeal_bot, mul_zero]
  have h_lt_hyp_154 : algebraMap (𝓞 L) L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr ha
  refine ⟨FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹) *
    ↑(aI.map (algebraMap (𝓞 L) (𝓞 L'))), ?_, ?_, ?_⟩
  · refine mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ((map_ne_zero _).mpr (inv_ne_zero h_lt_hyp_154)))
      (FractionalIdeal.coeIdeal_ne_zero.mpr
        ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective L L')).not.mpr haI))
  · intro d hd
    rw [h_eq_hyp_1068, FractionalIdeal.mem_singleton_mul] at hd
    obtain ⟨y, hy, rfl⟩ := hd
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    rw [map_mul]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr
      ⟨algebraMap (𝓞 L) (𝓞 L') r, Ideal.mem_map_of_mem _ hr, rfl⟩, rfl⟩
  · rw [h_eq_hyp_1068, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_span_singleton,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_algebraMap,
      Neron.WittSubspaceIdealsNs.finrank_eq_lem_298]
    simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast, Nat.cast_pow]
    rw [Neron.WittSubspaceIdealsNs.finrank_abs_eq_lem_12, mul_pow]
    norm_cast

end AbelianHeightsNs360

open AbelianHeightsNs360 in
public theorem abelian_heights_eq_lem_1828 : IsCoreArithmeticEqPred2222 := by
  intro g L K _ _ _ _ m J n matrix_eq_zero_lem_168 hn h_step_hyp_6248 core_arithmetic_eq_lem_7230
  classical
  obtain ⟨L₁, _, _, a₀, hPQ⟩ := Eventually2.core_arithmetic_eq_lem_264 h_step_hyp_6248 core_arithmetic_eq_lem_7230
  refine ⟨L₁, inferInstance, inferInstance, a₀, fun L' K' _ _ _ _ _ b₀ hc => ?_⟩
  obtain ⟨⟨c₀, hc₀, h_le_hyp_10350⟩, hS⟩ := hPQ L' K' b₀ hc
  letI : Algebra L L' := (b₀.comp a₀).toAlgebra
  have h_eq_hyp_1154 : (algebraMap L' K').comp (b₀.comp a₀) = (algebraMap K K').comp (algebraMap L K) := hc.1.symm
  set M := Neron.WittSubspaceIdealsNs.submoduleDef_270 L' K' (m.primeSpectrumCoeffDef L' K')
  have prop_fld_1538 : M ≠ ⊥ := fun h => h_le_hyp_10350 ((Submodule.eq_bot_iff _).mp h c₀ hc₀)
  obtain ⟨J', h_ne_zero_hyp_1926, h_step_hyp_62864, h_step_hyp_49780⟩ := core_arithmetic_eq_lem_266 (L' := L') matrix_eq_zero_lem_168
  have hbound : ∀ c ∈ M, ∀ w : HeightOneSpectrum (𝓞 L'), ∃ z ∈ J', w.valuation L' c ^ n ≤ w.valuation L' z := by
    intro c hc w
    obtain ⟨d, hd, hle⟩ := hS (b₀.comp a₀) h_eq_hyp_1154 w c hc
    exact ⟨_, h_step_hyp_62864 d hd, by rw [← map_pow]; exact hle⟩
  have h_ideal_le_hyp_20 : (1 : L') ∈ J' ⊔ 1 := (le_sup_right : (1 : FractionalIdeal (𝓞 L')⁰ L') ≤ J' ⊔ 1)
    ((FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩)
  have val_fld_2864 : J' ⊔ 1 ≠ 0 := by
    intro h
    rw [h] at h_ideal_le_hyp_20
    exact one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp h_ideal_le_hyp_20)
  have h_step_hyp_29554 : M ≤ ((J' ⊔ 1 : FractionalIdeal (𝓞 L')⁰ L') : Submodule (𝓞 L') L') := fun c hc =>
    abelian_heights_mem_of_prime_spectrum_ideal_lem val_fld_2864 fun w => by
      by_cases hw : w.valuation L' c ≤ 1
      · exact ⟨1, h_ideal_le_hyp_20, by rwa [map_one]⟩
      · obtain ⟨z, hz, hcz⟩ := hbound c hc w
        refine ⟨z, (le_sup_left : J' ≤ J' ⊔ 1) hz, le_trans ?_ hcz⟩
        calc w.valuation L' c = w.valuation L' c ^ 1 := (pow_one _).symm
          _ ≤ w.valuation L' c ^ n := pow_le_pow_right₀ (not_le.mp hw).le hn
  set I : FractionalIdeal (𝓞 L')⁰ L' := ⟨M, FractionalIdeal.isFractional_of_le h_step_hyp_29554⟩ with h_step_hyp_26416
  have hI0 : I ≠ 0 := by
    intro h
    apply prop_fld_1538
    simpa [h_step_hyp_26416] using congrArg FractionalIdeal.coeToSubmodule h
  refine ⟨I, hI0, rfl, ?_⟩
  have deriv_coeff_nat_deg_le_lem_6 : I ^ n ≤ J' := abelian_heights_le_of_prime_spectrum_ideal_lem h_ne_zero_hyp_1926 hn.ne' fun c hc w => hbound c hc w
  have hle := Neron.WittSubspaceIdealsNs.ideal_norm_ideal_le_lem (pow_ne_zero n hI0) deriv_coeff_nat_deg_le_lem_6
  rw [map_pow] at hle
  have h_lt_hyp_600 : (0 : ℝ) < ((FractionalIdeal.absNorm J : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm J ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr matrix_eq_zero_lem_168
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg J) (Ne.symm h0)
  have diff_on_diff_exists_lem_8 : (finrank L L' : ℝ) * Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
      n * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    rw [← Real.log_pow, ← Real.log_pow, ← h_step_hyp_49780]
    refine Real.log_le_log ?_ (by exact_mod_cast hle)
    rw [h_step_hyp_49780]
    exact pow_pos h_lt_hyp_600 _
  have h_lt_hyp_780 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_mem_hyp_3708 : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfin : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  rw [hfin]
  have h1 : Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) / (n * finrank ℚ L) ≤
      Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) / (finrank ℚ L * finrank L L') := by
    rw [div_le_div_iff₀ (mul_pos hnpos h_lt_hyp_780) (mul_pos h_lt_hyp_780 h_mem_hyp_3708)]
    nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_lt_hyp_780.le]
  have h2 : -(Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) / n +
      ∑ σ : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred σ).toReal / 2) / finrank ℚ L =
      -(Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) / (n * finrank ℚ L)) -
        (∑ σ : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred σ).toReal / 2) / finrank ℚ L := by
    field_simp
    ring
  rw [h2]
  linarith

end Arithmetic2.AbelianHeights.Dual
