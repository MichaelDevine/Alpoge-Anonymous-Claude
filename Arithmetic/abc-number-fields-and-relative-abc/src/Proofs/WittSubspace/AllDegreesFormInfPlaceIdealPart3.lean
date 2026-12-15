import Proofs.MatrixLinear.AllDegreesFormSubmoduleLePred26
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace Arithmetic2.AllDegreesForm

variable {F : Type*} [Field F] [NumberField F]

def IsInfPlaceIdealNormIdealIffPred (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F <
      √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}

private theorem inf_place_lt_lem {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp

private theorem finrank_eq_lem_216 {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) =
      convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convex_measure_eq_lem_4498 (by simpa using hr),
    convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]

theorem witt_subspace_exists_of_ideal_lem {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 * volume (IsInfPlaceIdealNormIdealIffPred I ε ∩ fundamentalDomain (latticeBasis F)) <
        volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with h_abs_hyp_130
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with h_step_hyp_12946
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 :=
        fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with h_step_hyp_22068
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with h_step_hyp_18288
  have hρ : 0 < ρ := by positivity
  have h_step_hyp_22572 : (6 * ρ) ^ d = K := by
    rw [h_step_hyp_18288, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := inf_place_ideal_norm_ideal_le_lem_2 hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε h_le_hyp_10118 => ?_⟩
  set R : ℝ := ρ / ε with h_step_hyp_48382
  have h_lt_hyp_346 : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp h_le_hyp_10118
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, h_card_hyp_132⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with h_step_hyp_56000
  have h_lt_hyp_1338 : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with h_step_hyp_36818
  set PolynomialRingsNs1114 := fundamentalDomain (latticeBasis F) with h_step_hyp_26868
  set T := hfin.toFinset.erase 0 with h_step_hyp_58650
  have hsub : IsInfPlaceIdealNormIdealIffPred I ε ∩ PolynomialRingsNs1114 ⊆
      ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ PolynomialRingsNs1114) := by
    rintro x ⟨⟨a, haI, ha0, b, h_eq_hyp_5670, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧
        normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← h_step_hyp_22068, ← h_step_hyp_22572] at h
      have core_arithmetic_eq_lem_23628 := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩,
      ⟨b, h_eq_hyp_5670, ?_⟩, hxF⟩
    · rw [h_step_hyp_48382, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [inf_place_lt_lem]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (IsInfPlaceIdealNormIdealIffPred I ε ∩ PolynomialRingsNs1114) with h_eq_hyp_2040
  have core_arithmetic_exists_lem_630 : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ PolynomialRingsNs1114)) *
            ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ PolynomialRingsNs1114) *
            ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, h_le_hyp_12114⟩ := Finset.mem_erase.mp ha
          exact ideal_norm_ideal_abs_exists_lem hI (hfin.mem_toFinset.mp h_le_hyp_12114).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with h_step_hyp_13634
  have h_eq_hyp_1326 : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume PolynomialRingsNs1114) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume PolynomialRingsNs1114)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume PolynomialRingsNs1114) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume PolynomialRingsNs1114)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [h_step_hyp_36818, finrank_eq_lem_216 h_lt_hyp_1338]
  have h_eq_hyp_5324 := volume_fundamentalDomain_latticeBasis F
  have h_ne_hyp_358 : volume PolynomialRingsNs1114 ≠ ⊤ := by rw [h_step_hyp_26868, h_eq_hyp_5324]; finiteness
  have h_ne_hyp_414 : m ≠ ⊤ := ne_top_of_le_ne_top h_ne_hyp_358 (measure_mono Set.inter_subset_right)
  set h_eq_hyp_4914 := (volume PolynomialRingsNs1114).toReal with h_step_hyp_27456
  have h_step_hyp_47260 : h_eq_hyp_4914 = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [h_step_hyp_27456, h_step_hyp_26868, h_eq_hyp_5324]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have h_lt_hyp_1214 : 0 < h_eq_hyp_4914 := by rw [h_step_hyp_47260]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have h_step_hyp_16688 : h_eq_hyp_4914 ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [h_step_hyp_47260, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have h_eq_hyp_6764 := ENNReal.toReal_mono (by finiteness) h_eq_hyp_1326
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal h_lt_hyp_1338.le, ENNReal.toReal_ofReal h_lt_hyp_346.le, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at h_eq_hyp_6764
  rw [← h_step_hyp_27456] at h_eq_hyp_6764
  set submodule_iff_lem_122 := m.toReal with h_step_hyp_34800
  have h_abs_hyp_162 : 0 ≤ submodule_iff_lem_122 := ENNReal.toReal_nonneg
  have h_le_hyp_8460 : ε * ρ * R = ρ ^ 2 := by rw [h_step_hyp_48382]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := h_step_hyp_22572
    rw [h_step_hyp_22068, mul_pow] at this
    have h_eq_hyp_8478 : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h_eq_hyp_8478, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, h_le_hyp_8460, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at h_eq_hyp_6764
  have hnum := finrank_lt_lem_34 F
  rw [← h_step_hyp_13634, ← h_abs_hyp_130] at hnum
  have h_eq_hyp_322 : submodule_iff_lem_122 * h_eq_hyp_4914 * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have h_lt_hyp_1622 : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_6764 h_lt_hyp_1622.le]
  have h_step_hyp_17680 : submodule_iff_lem_122 * h_eq_hyp_4914 * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| :=
    le_of_mul_le_mul_right h_eq_hyp_322 (by positivity)
  have h_card_le_hyp_212 : 2 * submodule_iff_lem_122 < h_eq_hyp_4914 := by
    have h_lt_hyp_1622 : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * submodule_iff_lem_122 * h_eq_hyp_4914 * 36 ^ d < h_eq_hyp_4914 * h_eq_hyp_4914 * 36 ^ d := by
      rw [← h_step_hyp_16688] at h_step_hyp_17680
      have hV2 : 0 < h_eq_hyp_4914 ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * submodule_iff_lem_122) * (h_eq_hyp_4914 * 36 ^ d) < h_eq_hyp_4914 * (h_eq_hyp_4914 * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have h_le_hyp_4158 : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) h_ne_hyp_414
  rw [← ENNReal.toReal_lt_toReal h_le_hyp_4158 h_ne_hyp_358, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact h_card_le_hyp_212

end Arithmetic2.AllDegreesForm

end

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace Arithmetic2.AllDegreesForm

theorem inf_place_ideal_norm_ideal_le_lem {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (polynomial_rings_eq_lem_496 : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
        w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact polynomial_rings_eq_lem_496 ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr polynomial_rings_eq_lem_496
  set J := I⁻¹ * S with matrix_eq_zero_lem_168
  have hIJ : I * J = S := by rw [matrix_eq_zero_lem_168, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have h_ne_hyp_426 : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀,
      FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => h_ne_hyp_426 (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact core_arithmetic_eq_lem_15176 w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]

end Arithmetic2.AllDegreesForm

end
