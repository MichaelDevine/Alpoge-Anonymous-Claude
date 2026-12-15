module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.AbelianHeights.NeronMatrixLinearEq

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual NumberField IsDedekindDomain Module Neron
open scoped NNReal ENNReal nonZeroDivisors

namespace AbelianHeightsNs438

theorem val_le_of_prime_spectrum_lem_38 {L : Type} [Field L] [NumberField L] {a : L →+* ArtinGaloisStruct462} {s : ArtinGaloisDefsNs6}
    {w : HeightOneSpectrum (𝓞 L)} (hs : s.WittSubspaceWeightNs2 a w) {x y : L} (h : s.v (a x) ≤ s.v (a y)) :
    w.valuation L x ≤ w.valuation L y := by
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by
      have : s.v (a x) = 0 := le_antisymm (by simpa using h) zero_le'
      simpa using this
    simp [hx]
  · have hy' : 0 < s.v (a y) := zero_lt_iff.2 (by simpa using hy)
    have hwy : 0 < w.valuation L y := zero_lt_iff.2 (by simpa using hy)
    have h1 : s.v (a (x / y)) ≤ 1 := by rw [map_div₀, map_div₀]; exact (div_le_one₀ hy').2 h
    have h2 := (hs (x / y)).1 h1
    rwa [map_div₀, div_le_one₀ hwy] at h2

theorem abelian_heights_ne_zero_lem_324 {x y : ℝ≥0} {N : ℝ≥0∞} (h1 : 1 ≤ (y : ℝ≥0∞) * N) (h2 : (x : ℝ≥0∞) * N ≤ 1) : x ≤ y := by
  have val_fld_4070 : N ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    exact absurd h1 (by norm_num)
  by_cases h_step_hyp_47464 : N = ⊤
  · subst h_step_hyp_47464
    have hx : (x : ℝ≥0∞) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      rw [ENNReal.mul_top coeff_ne_zero_of_val_lem] at h2
      exact absurd h2 (by simp)
    rw [ENNReal.coe_eq_zero] at hx
    rw [hx]
    exact zero_le'
  · lift N to ℝ≥0 using h_step_hyp_47464 with n
    have h := h2.trans h1
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 (by simpa using val_fld_4070))

theorem abelian_heights_mem_of_prime_spectrum_ideal_lem {L' : Type} [Field L'] [NumberField L'] {T : FractionalIdeal (𝓞 L')⁰ L'}
    (hT : T ≠ 0) {x : L'}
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

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem ideal_norm_ideal_finrank_ne_zero_lem {J : FractionalIdeal (𝓞 L)⁰ L} (matrix_eq_zero_lem_168 : J ≠ 0) :
    ∃ J' : FractionalIdeal (𝓞 L')⁰ L', J' ≠ 0 ∧
      (∀ T : FractionalIdeal (𝓞 L')⁰ L', (∀ d ∈ J, algebraMap L L' d ∈ T) → J' ≤ T) ∧
      ((FractionalIdeal.absNorm J' : ℚ) : ℝ) = ((FractionalIdeal.absNorm J : ℚ) : ℝ) ^ finrank L L' := by
  obtain ⟨a, aI, ha, h_eq_hyp_1068⟩ := FractionalIdeal.exists_eq_spanSingleton_mul J
  have haI : aI ≠ ⊥ := by
    rintro rfl
    apply matrix_eq_zero_lem_168
    rw [h_eq_hyp_1068, FractionalIdeal.coeIdeal_bot, mul_zero]
  have h_lt_hyp_154 : algebraMap (𝓞 L) L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr ha
  have hst : ∀ t : 𝓞 L, algebraMap (𝓞 L') L' (algebraMap (𝓞 L) (𝓞 L') t) =
      algebraMap L L' (algebraMap (𝓞 L) L t) := fun t => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹) *
    ↑(aI.map (algebraMap (𝓞 L) (𝓞 L'))), ?_, ?_, ?_⟩
  · refine mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ((map_ne_zero _).mpr (inv_ne_zero h_lt_hyp_154)))
      (FractionalIdeal.coeIdeal_ne_zero.mpr
        ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective L L')).not.mpr haI))
  · intro T hT
    rw [FractionalIdeal.mul_le]
    intro i hi j hj
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hi
    obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hj
    rw [smul_mul_assoc]
    refine (T : Submodule (𝓞 L') L').smul_mem r ?_
    refine Submodule.span_induction
      (p := fun y _ => algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' y ∈ T) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨t, ht, rfl⟩
      rw [hst, ← map_mul]
      refine hT _ ?_
      rw [h_eq_hyp_1068]
      exact FractionalIdeal.mem_singleton_mul.mpr ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
    · rw [map_zero, mul_zero]
      exact (T : Submodule (𝓞 L') L').zero_mem
    · intro x y _ _ hx hy
      rw [map_add, mul_add]
      exact (T : Submodule (𝓞 L') L').add_mem hx hy
    · intro c x _ hx
      have e : algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' (c • x) =
          c • (algebraMap L L' (algebraMap (𝓞 L) L a)⁻¹ * algebraMap (𝓞 L') L' x) := by
        rw [smul_eq_mul, map_mul, Algebra.smul_def]
        ring
      rw [e]
      exact (T : Submodule (𝓞 L') L').smul_mem c hx
  · rw [h_eq_hyp_1068, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_span_singleton,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_algebraMap,
      Neron.WittSubspaceIdealsNs.finrank_eq_lem_298]
    simp only [Rat.cast_mul, Rat.cast_abs, Rat.cast_natCast, Nat.cast_pow]
    rw [Neron.WittSubspaceIdealsNs.finrank_abs_eq_lem_12, mul_pow]
    norm_cast

end AbelianHeightsNs438

open AbelianHeightsNs438 in
public theorem abelian_heights_eq_lem_342 : IsCoreArithmeticEqPred1890 := by
  intro hF L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g m 𝔞 H prop_fld_466 supp_coeff_le_of_mvpoly_poly_lem_80 hst
  classical
  obtain ⟨L₁, _, _, a₀, hm⟩ := hst
  obtain ⟨a₁, ha₁⟩ := (hF.core_arithmetic_eq_lem_21558 L a).2.2.2 L₁ a₀
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, hψ₁⟩ := (hF.polynomial_rings_le_of_finrank_log_lem L K F a ψ polynomial_rings_eq_lem_148).2 L₁ a₀ a₁ ha₁
  obtain ⟨ψ₁, h_closed_hyp_6, h_step_hyp_32038, -⟩ := hψ₁ K₁ hK₁
  obtain ⟨I', h_le_hyp_778, h_step_hyp_8236, h_step_hyp_13310⟩ := hm L₁ K₁ (RingHom.id L₁) (by rw [RingHom.id_comp]; exact hK₁)
  have matrix_linear_exists_lem_288 : ∀ e, ψ₁ (algebraMap K K₁ e) = ψ e := fun e => congrArg (· e) h_step_hyp_32038
  have hbasis : LinearRecurrenceNs4 L₁ (algebraMap K K₁ ∘ fun j => (m.coord j : K)) := by
    rw [(hF.core_arithmetic_eq_lem_548 L₁ K₁ F a₁ ψ₁ h_closed_hyp_6 g 0 _).1]
    have h := (hF.core_arithmetic_eq_lem_548 L K F a ψ polynomial_rings_eq_lem_148 g 0 (fun j => (m.coord j : K))).1.mp ((hF.core_arithmetic_eq_lem_14966 L K g).1 m).1
    convert h using 1
    funext j
    simp [matrix_linear_exists_lem_288]
  have hN := hF.core_arithmetic_eq_lem_360 L₁ K₁ F a₁ ψ₁ h_closed_hyp_6 g (algebraMap K K₁ m.coeff)
    (algebraMap K K₁ ∘ fun j => (m.coord j : K)) I' hbasis h_le_hyp_778 (by rw [h_step_hyp_8236]; rfl)
  have hmem : ∀ c ∈ 𝔞, a₀ c ∈ I' := by
    intro c hc
    refine abelian_heights_mem_of_prime_spectrum_ideal_lem h_le_hyp_778 fun w => ?_
    obtain ⟨s, hs⟩ := (hF.core_arithmetic_eq_lem_21558 L₁ a₁).1 w
    obtain ⟨c', hc', h1⟩ := hN s
    simp only [Function.comp_def, matrix_linear_exists_lem_288] at h1
    refine ⟨c', hc', val_le_of_prime_spectrum_lem_38 hs ?_⟩
    rw [← RingHom.comp_apply a₁ a₀, ha₁]
    exact abelian_heights_ne_zero_lem_324 h1 (supp_coeff_le_of_mvpoly_poly_lem_80 c hc s)
  obtain ⟨e, he, coreArithmeticDef_1336⟩ := I'.isFractional
  have coeff_ne_zero_of_val_lem : e ≠ 0 := nonZeroDivisors.ne_zero he
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {e}))
  have core_arithmetic_le_lem_1142 : Ideal.absNorm (Ideal.span {e}) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.2 (by simpa using coeff_ne_zero_of_val_lem)
  have h_eq_hyp_7502 : IsFractional (𝓞 L)⁰ (𝔞 : Submodule (𝓞 L) L) := by
    refine ⟨(Ideal.absNorm (Ideal.span {e}) : 𝓞 L), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast core_arithmetic_le_lem_1142),
      fun c hc => ?_⟩
    obtain ⟨r, hr⟩ := coreArithmeticDef_1336 _ (hmem c hc)
    have hint : IsIntegral ℤ (a₀ ((Ideal.absNorm (Ideal.span {e}) : L) * c)) := by
      rw [map_mul, map_natCast]
      have : (Ideal.absNorm (Ideal.span {e}) : L₁) * a₀ c = algebraMap (𝓞 L₁) L₁ (e' * r) := by
        rw [map_mul, hr, Algebra.smul_def, ← mul_assoc, ← map_mul, matrix_linear_eq_zero_lem_1192, map_natCast]
      rw [this]
      exact (IsIntegralClosure.isIntegral_iff (A := 𝓞 L₁)).2 ⟨e' * r, rfl⟩
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).1
      ((isIntegral_algHom_iff a₀.toIntAlgHom a₀.injective).1 hint)
    exact ⟨y, by rw [hy, Algebra.smul_def, map_natCast]⟩
  set I : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔞, h_eq_hyp_7502⟩ with h_step_hyp_26416
  have hI0 : I ≠ 0 := by
    intro h
    apply prop_fld_466
    simpa [h_step_hyp_26416] using congrArg FractionalIdeal.coeToSubmodule h
  refine ⟨I, hI0, rfl, ?_⟩
  letI : Algebra L L₁ := a₀.toAlgebra
  obtain ⟨J', h_ne_zero_hyp_1926, h_step_hyp_6968, h_step_hyp_49780⟩ := ideal_norm_ideal_finrank_ne_zero_lem (L' := L₁) hI0
  have hle := Neron.WittSubspaceIdealsNs.ideal_norm_ideal_le_lem h_ne_zero_hyp_1926 (h_step_hyp_6968 I' fun d hd => hmem d hd)
  have h_ideal_norm_ideal_lt_hyp_4 : (0 : ℝ) < ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
  have h_ideal_norm_ideal_lt_hyp_14 : (0 : ℝ) < ((FractionalIdeal.absNorm I' : ℚ) : ℝ) := by
    have h0 : FractionalIdeal.absNorm I' ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr h_le_hyp_778
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I') (Ne.symm h0)
  have diff_on_diff_exists_lem_8 : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) ≤
      finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by
    rw [← Real.log_pow, ← h_step_hyp_49780]
    exact Real.log_le_log h_ideal_norm_ideal_lt_hyp_14 (by exact_mod_cast hle)
  have hD : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_mem_hyp_3708 : (0 : ℝ) < finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hfin : (finrank ℚ L₁ : ℝ) = finrank ℚ L * finrank L L₁ := by
    rw [← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  have key : Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) / finrank ℚ L₁ ≤
      Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) / finrank ℚ L := by
    rw [hfin, div_le_div_iff₀ (mul_pos hD h_mem_hyp_3708) hD]
    calc Real.log ((FractionalIdeal.absNorm I' : ℚ) : ℝ) * finrank ℚ L
        ≤ finrank L L₁ * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * finrank ℚ L :=
          mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 hD.le
      _ = Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) * (finrank ℚ L * finrank L L₁) := by ring
  beta_reduce at h_step_hyp_13310
  linarith

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
