import Proofs.WittSubspace.AllDegreesFormLinIndepEq

namespace Arithmetic2.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding WittSubspaceNs70
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma ideal_norm_ideal_eq_lem_2 (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def IsWittSubspaceLePred86 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma witt_subspace_le_lem_84 : 1 ≤ IsWittSubspaceLePred86 𝔽 := by
  unfold IsWittSubspaceLePred86
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma abs_ne_zero_lem_86 {x : 𝓞 𝔽} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma finrank_abs_ne_zero_lem {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (IsWittSubspaceLePred86 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with h_step_hyp_57466
  have hN : 1 ≤ N := abs_ne_zero_lem_86 hx
  set M := IsWittSubspaceLePred86 𝔽
  have hM : 1 ≤ M := witt_subspace_le_lem_84
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [h_step_hyp_45322, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽)) (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, h_step_hyp_57466]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [ideal_norm_ideal_eq_lem_2, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow matrix_linear_exists_lem_1318, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 = ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ matrix_linear_exists_lem_1318] at this
    exact this.le

private lemma abs_eq_lem_148 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, abs_eq_lem_148 χ hmul ha k]
      push_cast
      ring

private lemma log_abs_le_lem_10 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : artinGaloisDef q = Real.log |(q : ℝ)| := by
  rw [artinGaloisDef, max_eq_right hq]

private lemma witt_subspace_le_lem_252 (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * logHeightFinrankDef_2 a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * logNorm a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := abs_ne_zero_lem_86 ha
  set M := IsWittSubspaceLePred86 𝔽
  have hM : 1 ≤ M := witt_subspace_le_lem_84
  have diff_on_diff_exists_lem_8 : logNorm a = Real.log N / d := by
    rw [logNorm, log_abs_le_lem_10 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := finrank_abs_ne_zero_lem (pow_ne_zero k ha)
    have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) h_step_hyp_21172, abs_eq_lem_148 χ hmul ha k]
      linarith [(supp_coeff_le_of_mvpoly_poly_lem_80 z h_step_hyp_21172).1]
    have h_le_hyp_9864 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [h_le_hyp_9864] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have matrix_linear_le_lem_796 : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : logHeightFinrankDef_2 y ≤ (Real.log M + k * Real.log N) / d := by
      rw [logHeightFinrankDef_2]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le matrix_linear_le_lem_796 hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (supp_coeff_le_of_mvpoly_poly_lem_80 y hy0).2
    have h4 : c * logHeightFinrankDef_2 y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) = c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [diff_on_diff_exists_lem_8]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem witt_subspace_eq_lem_706 : WittSubspaceStruct324 := by
  intro 𝔽 _ _ χ c C hc hmul supp_coeff_le_of_mvpoly_poly_lem_80 hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have core_arithmetic_le_lem_1142 : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := abs_ne_zero_lem_86 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have h_lt_hyp_842 : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact core_arithmetic_le_lem_1142 hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos h_lt_hyp_842).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ core_arithmetic_le_lem_1142 h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha polynomial_rings_eq_lem_496, ← hb, hint n core_arithmetic_le_lem_1142, log_abs_le_lem_10 hN]
  have h_eq_hyp_4108 := witt_subspace_le_lem_252 χ c C hc hmul supp_coeff_le_of_mvpoly_poly_lem_80 polynomial_rings_eq_lem_496
  have h_le_hyp_7502 := witt_subspace_le_lem_252 χ c C hc hmul supp_coeff_le_of_mvpoly_poly_lem_80 ha
  have hlb : logNorm b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [logNorm, hnb, log_abs_le_lem_10 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : logNorm a = Real.log |(n : ℝ)| / d := by
    rw [logNorm, ← hn, log_abs_le_lem_10 hN]
  rw [hlb] at h_eq_hyp_4108
  rw [hla] at h_le_hyp_7502 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast h_lt_hyp_842
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at h_eq_hyp_4108
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) = c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm h_le_hyp_7502
  linarith

end Arithmetic2.AllDegreesForm
