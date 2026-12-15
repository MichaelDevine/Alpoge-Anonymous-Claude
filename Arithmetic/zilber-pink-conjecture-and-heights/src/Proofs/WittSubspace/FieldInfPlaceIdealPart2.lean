module
public import Mathlib

@[expose] public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace AnalyticZeroFree.Field

variable (L : Type*) [Field L] [NumberField L]

private theorem inf_place_prop_of_ideal_norm_ideal_lem_4 (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) = ∏ w : InfinitePlace L, w (π : L) ^ mult w := by
  rw [prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  simp only [Int.cast_abs, Rat.cast_abs, Rat.cast_intCast]

private theorem inf_place_lt_of_ideal_norm_lem :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, π ≠ 0 ∧ ∀ w : InfinitePlace L,
      w (π : L) < B * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  set M := minkowskiBound L (1 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) with hM
  have h_ne_hyp_8 : M ≠ ⊤ := (minkowskiBound_lt_top L _).ne
  have prop_fld_1538 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  refine ⟨M.toReal + 1, by linarith, fun 𝔞 prop_fld_466 => ?_⟩
  set d := Module.finrank ℚ L with hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := Module.finrank_pos.ne'
  set N : ℝ := (Ideal.absNorm 𝔞 : ℝ) with hN
  have h_le_hyp_1950 : 0 < N := by
    rw [hN]; exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr prop_fld_466)
  set B := M.toReal + 1 with hB
  have hB1 : 1 ≤ B := by linarith
  set s := N ^ ((1 : ℝ) / d) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos h_le_hyp_1950 _
  have artin_galois_eq_lem_3870 : s ^ d = N := by rw [hs, one_div, Real.rpow_inv_natCast_pow h_le_hyp_1950.le core_arithmetic_exists_lem_828]
  set t := B * s with ht
  have matrix_linear_exists_lem_1318 : 0 < t := mul_pos (by linarith) hs0
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    Units.mk0 (𝔞 : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr prop_fld_466)
  let f : InfinitePlace L → NNReal := fun _ => t.toNNReal
  have hI : minkowskiBound L I = ENNReal.ofReal N * M := by
    simp only [hM, minkowskiBound]
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis L I,
      volume_fundamentalDomain_fractionalIdealLatticeBasis L 1]
    simp only [I, Units.val_one, Units.val_mk0, FractionalIdeal.absNorm_one,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, Rat.cast_one, ENNReal.ofReal_one, one_mul,
      hN, mul_assoc]
  have hvol : ENNReal.ofReal (t ^ d) ≤ MeasureTheory.volume (convexBodyLT L f) := by
    rw [convexBodyLT_volume]
    simp only [f]
    rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq, ← hd, ENNReal.ofReal_pow matrix_linear_exists_lem_1318.le]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast one_le_convexBodyLTFactor L)
  have hlt : minkowskiBound L I < MeasureTheory.volume (convexBodyLT L f) := by
    refine lt_of_lt_of_le ?_ hvol
    rw [hI, ← ENNReal.ofReal_toReal h_ne_hyp_8, ← ENNReal.ofReal_mul h_le_hyp_1950.le,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have val_fld_5832 : M.toReal < B ^ d := lt_of_lt_of_le (by linarith) (le_self_pow₀ hB1 core_arithmetic_exists_lem_828)
    calc N * M.toReal < N * B ^ d := mul_lt_mul_of_pos_left val_fld_5832 h_le_hyp_1950
      _ = t ^ d := by rw [ht, mul_pow, artin_galois_eq_lem_3870, mul_comm]
  obtain ⟨a, ha, ha0, haw⟩ := exists_ne_zero_mem_ideal_lt L I hlt
  simp only [I, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨π, hπ, rfl⟩ := ha
  refine ⟨π, hπ, ?_, fun w => ?_⟩
  · rintro rfl
    exact ha0 (by simp)
  · have := haw w
    simp only [f, Real.coe_toNNReal _ matrix_linear_exists_lem_1318.le] at this
    exact this

theorem ideal_norm_ideal_le_lem_4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ →
      ∃ π ∈ 𝔞, π ≠ 0 ∧
        (∀ σ : L →+* ℂ,
          c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
          ‖σ (π : L)‖ ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
        ∃ 𝔪 : Ideal (𝓞 L), Ideal.span {π} = 𝔞 * 𝔪 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ C ∧
          𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} := by
  classical
  obtain ⟨B, hB1, hB⟩ := inf_place_lt_of_ideal_norm_lem L
  set d := Module.finrank ℚ L with hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := Module.finrank_pos.ne'
  have hB0 : 0 < B := by linarith
  have h_step_hyp_16512 : 0 < B ^ d := pow_pos hB0 d
  have h_le_hyp_10568 : B ≤ B ^ d := le_self_pow₀ hB1 core_arithmetic_exists_lem_828
  refine ⟨1 / B ^ d, B ^ d, by positivity, h_step_hyp_16512, fun 𝔞 prop_fld_466 => ?_⟩
  obtain ⟨π, hπ, nat_deg_lt_fld_2, h_dvd_hyp_206⟩ := hB 𝔞 prop_fld_466
  set N : ℝ := (Ideal.absNorm 𝔞 : ℝ) with hN
  have h_le_hyp_1950 : 0 < N := by
    rw [hN]; exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr prop_fld_466)
  set s := N ^ ((1 : ℝ) / d) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos h_le_hyp_1950 _
  have artin_galois_eq_lem_3870 : s ^ d = N := by rw [hs, one_div, Real.rpow_inv_natCast_pow h_le_hyp_1950.le core_arithmetic_exists_lem_828]
  set t := B * s with ht
  have matrix_linear_exists_lem_1318 : 0 < t := mul_pos hB0 hs0
  have htd : t ^ d = B ^ d * N := by rw [ht, mul_pow, artin_galois_eq_lem_3870]
  have hP := inf_place_prop_of_ideal_norm_ideal_lem_4 L π
  have hnn : ∀ (w : InfinitePlace L) (x : L), 0 ≤ w x := fun w x => AbsoluteValue.nonneg _ x
  have hT : ∏ w : InfinitePlace L, t ^ mult w = t ^ d := by
    rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have h_abs_le_hyp_186 : ∏ w : InfinitePlace L, w (π : L) ^ mult w ≤ t ^ d := by
    rw [← hT]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hnn _ _) _)
      (fun w _ => pow_le_pow_left₀ (hnn _ _) (h_dvd_hyp_206 w).le _)
  have h_step_hyp_33902 : Ideal.span {π} ≤ 𝔞 := (Ideal.span_singleton_le_iff_mem _).mpr hπ
  have h_ideal_hyp_130 : Ideal.absNorm (Ideal.span {π}) ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (by simpa using nat_deg_lt_fld_2)
  have h_eq_zero_hyp_4 : N ≤ ∏ w : InfinitePlace L, w (π : L) ^ mult w := by
    rw [← hP, hN]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_ideal_hyp_130) (Ideal.absNorm_dvd_absNorm_of_le h_step_hyp_33902)
  obtain ⟨𝔪, h_step_hyp_60104⟩ := Ideal.dvd_iff_le.mpr h_step_hyp_33902
  have hm : (Ideal.absNorm 𝔪 : ℝ) ≤ B ^ d := by
    have h1 : N * Ideal.absNorm 𝔪 ≤ N * B ^ d := by
      calc N * Ideal.absNorm 𝔪 = Ideal.absNorm (Ideal.span {π}) := by
            rw [h_step_hyp_60104, map_mul, Nat.cast_mul]
        _ ≤ t ^ d := hP ▸ h_abs_le_hyp_186
        _ = N * B ^ d := by rw [htd, mul_comm]
    exact le_of_mul_le_mul_left h1 h_le_hyp_1950
  have h_ideal_hyp_84 : 𝔪 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h_step_hyp_60104
    exact nat_deg_lt_fld_2 h_step_hyp_60104
  refine ⟨π, hπ, nat_deg_lt_fld_2, fun σ => ⟨?_, ?_⟩, 𝔪, h_step_hyp_60104, hm, ?_⟩
  · rw [← InfinitePlace.apply]
    set w := InfinitePlace.mk σ
    by_contra hle
    have hlt := not_le.mp hle
    have hx0 : 0 ≤ w (π : L) := hnn _ _
    have hm0 : mult w ≠ 0 := mult_pos.ne'
    set E := ∏ w' ∈ Finset.univ.erase w, t ^ mult w' with hE
    have h_step_hyp_4904 : 0 < E := Finset.prod_pos (fun _ _ => pow_pos matrix_linear_exists_lem_1318 _)
    have hQ : ∏ w' ∈ Finset.univ.erase w, w' (π : L) ^ mult w' ≤ E :=
      Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (hnn _ _) _)
        (fun w' _ => pow_le_pow_left₀ (hnn _ _) (h_dvd_hyp_206 w').le _)
    have hsplit : t ^ mult w * E = t ^ d := by
      rw [← hT]; exact Finset.mul_prod_erase _ (fun w' => t ^ mult w') (Finset.mem_univ w)
    have hc1 : 1 / B ^ d ≤ 1 := by rw [div_le_one h_step_hyp_16512]; exact one_le_pow₀ hB1
    have key : w (π : L) ^ mult w < 1 / B ^ d * s ^ mult w := by
      calc w (π : L) ^ mult w < (1 / B ^ d * s) ^ mult w := pow_lt_pow_left₀ hlt hx0 hm0
        _ = (1 / B ^ d) ^ mult w * s ^ mult w := mul_pow _ _ _
        _ ≤ 1 / B ^ d * s ^ mult w := by
          gcongr; exact pow_le_of_le_one (by positivity) hc1 hm0
    have hsB : s ^ mult w ≤ t ^ mult w :=
      pow_le_pow_left₀ hs0.le (le_mul_of_one_le_left hs0.le hB1) _
    have : N < N := calc
      N ≤ ∏ w' : InfinitePlace L, w' (π : L) ^ mult w' := h_eq_zero_hyp_4
      _ = w (π : L) ^ mult w * ∏ w' ∈ Finset.univ.erase w, w' (π : L) ^ mult w' :=
          (Finset.mul_prod_erase _ (fun w' : InfinitePlace L => w' (π : L) ^ mult w')
            (Finset.mem_univ w)).symm
      _ ≤ w (π : L) ^ mult w * E := mul_le_mul_of_nonneg_left hQ (pow_nonneg hx0 _)
      _ < 1 / B ^ d * s ^ mult w * E := mul_lt_mul_of_pos_right key h_step_hyp_4904
      _ ≤ 1 / B ^ d * t ^ mult w * E := by gcongr
      _ = 1 / B ^ d * t ^ d := by rw [mul_assoc, hsplit]
      _ = N := by rw [htd]; field_simp
    exact lt_irrefl _ this
  · rw [← InfinitePlace.apply]
    calc InfinitePlace.mk σ (π : L) ≤ B * s := (h_dvd_hyp_206 _).le
      _ ≤ B ^ d * s := mul_le_mul_of_nonneg_right h_le_hyp_10568 hs0.le
  · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    have hk : Ideal.absNorm 𝔪 ≤ ⌈B ^ d⌉₊ := by
      have := hm.trans (Nat.le_ceil (B ^ d))
      exact_mod_cast this
    obtain ⟨q, hq⟩ := Nat.dvd_factorial
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h_ideal_hyp_84)) hk
    rw [hq, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem 𝔪)

end AnalyticZeroFree.Field
