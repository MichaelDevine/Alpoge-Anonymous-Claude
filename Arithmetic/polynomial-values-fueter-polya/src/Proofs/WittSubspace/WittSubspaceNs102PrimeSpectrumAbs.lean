module
public import Proofs.WittSubspace.WittSubspaceNs102Iff328
public import Proofs.AbelianHeights.WittSubspaceNs102PrimeSpectrumNe
public import Proofs.WittSubspace.WittSubspaceNs102MvpolyPolyFinPart2

@[expose] public section

namespace WittSubspaceNs102

open NumberField IsDedekindDomain Real Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem prime_spectrum_val_abs_ne_lem_6 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage (f := FinitePlace.mk) ?_).subset ?_
  · intro v _ w _ h
    exact FinitePlace.mk_eq_iff.mp h
  · intro v core_arithmetic_eq_lem_15176 h
    have h_step_hyp_30152 : valPrimeSpectrumDef_6 v x ≠ 0 := (val_iff_lem_332 v hx).mpr core_arithmetic_eq_lem_15176
    have h1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    simp only [fin_place_ideal_norm_ideal_eq_lem_2 v hx] at h
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').not.mpr (neg_ne_zero.mpr h_step_hyp_30152) h

private theorem prime_spectrum_fin_place_ideal_norm_ne_zero_lem (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal) := by
  apply log_nonneg
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

private theorem abelian_heights_le_lem_66 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (core_arithmetic_eq_lem_23628 : 6 ∣ n)
    (h_eq_hyp_8556 : (n : 𝓞 F) ∉ v.asIdeal) : valPrimeSpectrumDef_6 v (1728 : F) = 0 := by
  have h := abelian_heights_eq_zero_of_prime_spectrum_ideal_lem v h_eq_hyp_8556 (m := 1728) (k := 6)
    (Nat.dvd_trans (by norm_num) (pow_dvd_pow_of_dvd core_arithmetic_eq_lem_23628 6))
  exact_mod_cast h

private theorem witt_subspace_eq_of_prime_spectrum_ideal_lem_2 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (core_arithmetic_eq_lem_23628 : 6 ∣ n)
    (h_eq_hyp_8556 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj0 : j ≠ 0) :
    valPrimeSpectrumDef_6 v (j / 1728) = valPrimeSpectrumDef_6 v j := by
  have h := abelian_heights_eq_lem_828 v (x := 1728) (y := j / 1728) (by norm_num) (div_ne_zero hj0 (by norm_num))
  rwa [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0), abelian_heights_le_lem_66 core_arithmetic_eq_lem_23628 h_eq_hyp_8556, zero_add, eq_comm] at h

private theorem witt_subspace_eq_of_prime_spectrum_ideal_lem {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (core_arithmetic_eq_lem_23628 : 6 ∣ n)
    (h_eq_hyp_8556 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj1 : j ≠ 1728) :
    valPrimeSpectrumDef_6 v (j / 1728 - 1) = valPrimeSpectrumDef_6 v (j - 1728) := by
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have h := abelian_heights_eq_lem_828 v (x := 1728) (y := j / 1728 - 1) (by norm_num) hx1
  rw [abelian_heights_le_lem_66 core_arithmetic_eq_lem_23628 h_eq_hyp_8556, zero_add] at h
  rw [← h]
  congr 1
  field_simp

private theorem witt_subspace_le_lem_410 {L X : ℝ} {k : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hX : (k : ℝ) ≤ X) :
    L ≤ 1 / k * (X * L) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc L = 1 / k * (k * L) := by field_simp
    _ ≤ 1 / k * (X * L) := by gcongr

private theorem ideal_norm_ideal_le_of_fin_place_lem_44 {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (core_arithmetic_eq_lem_23628 : 6 ∣ n)
    (hn : n ≠ 0) (hM : 0 < M) (v : HeightOneSpectrum (𝓞 F))
    (core_arithmetic_eq_lem_15176 : v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1) :
    log (Ideal.absNorm v.asIdeal) ≤
      ((max (valPrimeSpectrumDef_6 v (n : F)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (primeSpectrumDef_66 n j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      (primeSpectrumDef_38 n M j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      1 / 3 * (((max (valPrimeSpectrumDef_6 v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / 2 * (((max (valPrimeSpectrumDef_6 v (j / 1728 - 1)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / M * (((max (-valPrimeSpectrumDef_6 v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  set L := log (Ideal.absNorm v.asIdeal)
  have hL : 0 ≤ L := prime_spectrum_fin_place_ideal_norm_ne_zero_lem v
  have hx0 : j / 1728 ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ a : ℤ, 0 ≤ ((max a 0 : ℤ) : ℝ) * L := fun a =>
    mul_nonneg (by exact_mod_cast le_max_right a 0) hL
  have hE := Set.indicator_nonneg (s := primeSpectrumDef_66 n j)
    (fun w _ => prime_spectrum_fin_place_ideal_norm_ne_zero_lem (F := F) w) v
  have hP := Set.indicator_nonneg (s := primeSpectrumDef_38 n M j)
    (fun w _ => prime_spectrum_fin_place_ideal_norm_ne_zero_lem (F := F) w) v
  have core_arithmetic_le_lem_1142 := h0 (valPrimeSpectrumDef_6 v (n : F))
  have ha0 := h0 (valPrimeSpectrumDef_6 v (j / 1728))
  have polynomial_rings_eq_lem_496 := h0 (valPrimeSpectrumDef_6 v (j / 1728 - 1))
  have hc0 := h0 (-valPrimeSpectrumDef_6 v (j / 1728))
  have polynomial_rings_eq_lem_5864 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ha0
  have hb2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) polynomial_rings_eq_lem_496
  have hcM := mul_nonneg (one_div_nonneg.mpr hM'.le) hc0
  by_cases h_eq_hyp_8556 : (n : 𝓞 F) ∈ v.asIdeal
  · have h1 := abelian_heights_le_of_prime_spectrum_val_lem_2 v hn h_eq_hyp_8556
    have h2 : L ≤ ((max (valPrimeSpectrumDef_6 v (n : F)) 0 : ℤ) : ℝ) * L := by
      rw [max_eq_left (by omega)]
      have : (1 : ℝ) ≤ valPrimeSpectrumDef_6 v (n : F) := by exact_mod_cast h1
      nlinarith
    linarith
  have h_ne_hyp_46 := witt_subspace_eq_of_prime_spectrum_ideal_lem_2 core_arithmetic_eq_lem_23628 h_eq_hyp_8556 hj0
  have h_step_hyp_15650 := witt_subspace_eq_of_prime_spectrum_ideal_lem core_arithmetic_eq_lem_23628 h_eq_hyp_8556 hj1
  have hab : valPrimeSpectrumDef_6 v (j / 1728) ≠ 0 ∨ valPrimeSpectrumDef_6 v (j / 1728 - 1) ≠ 0 := by
    rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · exact Or.inl ((val_iff_lem_332 v hx0).mpr core_arithmetic_eq_lem_15176)
    · exact Or.inr ((val_iff_lem_332 v hx1).mpr core_arithmetic_eq_lem_15176)
  rcases lt_trichotomy (valPrimeSpectrumDef_6 v (j / 1728)) 0 with ha | ha | ha
  · by_cases polynomial_rings_eq_of_mvpoly_poly_lem_560 : -valPrimeSpectrumDef_6 v (j / 1728) < M
    · have hmem : v ∈ primeSpectrumDef_38 n M j := ⟨h_eq_hyp_8556, by rw [← h_ne_hyp_46]; omega, by rw [← h_ne_hyp_46]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560⟩
      rw [Set.indicator_of_mem hmem] at hP ⊢
      linarith
    · have key : L ≤ 1 / M * (((max (-valPrimeSpectrumDef_6 v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply witt_subspace_le_lem_410 hM hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (M : ℤ) ≤ -valPrimeSpectrumDef_6 v (j / 1728))
      linarith
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hb1 : 0 < valPrimeSpectrumDef_6 v (j / 1728 - 1) :=
      lt_of_le_of_ne (val_le_lem_252 v ha.ge) (Ne.symm hb)
    by_cases hb2' : valPrimeSpectrumDef_6 v (j / 1728 - 1) = 1
    · have hmem : v ∈ primeSpectrumDef_66 n j := ⟨h_eq_hyp_8556, Or.inr (Or.inr (by rw [← h_step_hyp_15650]; exact hb2'))⟩
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 2 * (((max (valPrimeSpectrumDef_6 v (j / 1728 - 1)) 0 : ℤ) : ℝ) * L) := by
        apply witt_subspace_le_lem_410 (k := 2) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (2 : ℤ) ≤ valPrimeSpectrumDef_6 v (j / 1728 - 1))
      linarith
  · by_cases matrix_linear_eq_lem_2406 : valPrimeSpectrumDef_6 v (j / 1728) ≤ 2
    · have hmem : v ∈ primeSpectrumDef_66 n j := by
        refine ⟨h_eq_hyp_8556, ?_⟩
        rw [← h_ne_hyp_46]
        omega
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 3 * (((max (valPrimeSpectrumDef_6 v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply witt_subspace_le_lem_410 (k := 3) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (3 : ℤ) ≤ valPrimeSpectrumDef_6 v (j / 1728))
      linarith

theorem witt_subspace_le_lem_518 {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (core_arithmetic_eq_lem_23628 : 6 ∣ n) (hn : n ≠ 0)
    (hM : 0 < M) :
    logarithmicRadical (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + idealNormIdealDiscrDef (primeSpectrumDef_66 n j) +
      idealNormIdealDiscrDef (primeSpectrumDef_38 n M j) + 2 * log 1728 := by
  set x : F := j / 1728
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun w => log (Ideal.absNorm w.asIdeal)
  have hx0 : x ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}
  have hS : S.Finite :=
    ((prime_spectrum_val_abs_ne_lem_6 hx0).union (prime_spectrum_val_abs_ne_lem_6 hx1)).subset
      fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  set T := hS.toFinset
  have hST : S = (T : Set _) := hS.coe_toFinset.symm
  have h_step_hyp_15220 : logarithmicRadical x = (∑ v ∈ T, L v) / finrank ℚ F := by
    unfold logarithmicRadical
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum L hS
  have h_step_hyp_44462 : ∀ E : Set (HeightOneSpectrum (𝓞 F)), E ⊆ S →
      idealNormIdealDiscrDef E = (∑ v ∈ T, E.indicator L v) / finrank ℚ F := by
    intro E hE
    unfold idealNormIdealDiscrDef
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    exact (Set.support_indicator_subset).trans (hST ▸ hE)
  have h_log_sum_mem_hyp_16 : primeSpectrumDef_66 n j ⊆ S := by
    rintro v ⟨h_eq_hyp_8556, core_arithmetic_eq_lem_15176⟩
    have h_ne_hyp_46 := witt_subspace_eq_of_prime_spectrum_ideal_lem_2 core_arithmetic_eq_lem_23628 h_eq_hyp_8556 hj0
    have h_step_hyp_15650 := witt_subspace_eq_of_prime_spectrum_ideal_lem core_arithmetic_eq_lem_23628 h_eq_hyp_8556 hj1
    rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · exact Or.inl ((val_iff_lem_332 v hx0).mp (by rw [h_ne_hyp_46, core_arithmetic_eq_lem_15176]; norm_num))
    · exact Or.inl ((val_iff_lem_332 v hx0).mp (by rw [h_ne_hyp_46, core_arithmetic_eq_lem_15176]; norm_num))
    · exact Or.inr ((val_iff_lem_332 v hx1).mp (by rw [h_step_hyp_15650, core_arithmetic_eq_lem_15176]; norm_num))
  have h_step_hyp_36616 : primeSpectrumDef_38 n M j ⊆ S := by
    rintro v ⟨h_eq_hyp_8556, core_arithmetic_eq_lem_15176, -⟩
    have h_ne_hyp_46 := witt_subspace_eq_of_prime_spectrum_ideal_lem_2 core_arithmetic_eq_lem_23628 h_eq_hyp_8556 hj0
    exact Or.inl ((val_iff_lem_332 v hx0).mp (by rw [h_ne_hyp_46]; omega))
  have hsum : ∑ v ∈ T, L v ≤
      ∑ v ∈ T, ((max (valPrimeSpectrumDef_6 v (n : F)) 0 : ℤ) : ℝ) * L v +
      ∑ v ∈ T, (primeSpectrumDef_66 n j).indicator L v +
      ∑ v ∈ T, (primeSpectrumDef_38 n M j).indicator L v +
      1 / 3 * ∑ v ∈ T, ((max (valPrimeSpectrumDef_6 v x) 0 : ℤ) : ℝ) * L v +
      1 / 2 * ∑ v ∈ T, ((max (valPrimeSpectrumDef_6 v (x - 1)) 0 : ℤ) : ℝ) * L v +
      1 / M * ∑ v ∈ T, ((max (-valPrimeSpectrumDef_6 v x) 0 : ℤ) : ℝ) * L v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 =>
      ideal_norm_ideal_le_of_fin_place_lem_44 hj0 hj1 core_arithmetic_eq_lem_23628 hn hM v ((hS.mem_toFinset).mp core_arithmetic_eq_lem_15176)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ v ∈ T, ((max (valPrimeSpectrumDef_6 v (n : F)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * log n := by
    rw [← log_height_finrank_eq_lem_68 hn]
    exact log_height_ideal_norm_le_of_prime_spectrum_lem_2 hn' T
  have h2 : ∑ v ∈ T, ((max (valPrimeSpectrumDef_6 v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact log_height_ideal_norm_le_of_prime_spectrum_lem_2 hx0 T
  have h3 : ∑ v ∈ T, ((max (valPrimeSpectrumDef_6 v (x - 1)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht (x - 1) := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact log_height_ideal_norm_le_of_prime_spectrum_lem_2 hx1 T
  have h4 : ∑ v ∈ T, ((max (-valPrimeSpectrumDef_6 v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact log_height_ideal_norm_le_of_prime_spectrum_lem hx0 T
  have h_eq_hyp_1048 := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.mpr hM'.le)
  have hE : ∑ v ∈ T, (primeSpectrumDef_66 n j).indicator L v =
      idealNormIdealDiscrDef (primeSpectrumDef_66 n j) * finrank ℚ F := by
    rw [h_step_hyp_44462 _ h_log_sum_mem_hyp_16, div_mul_cancel₀ _ hd.ne']
  have hP : ∑ v ∈ T, (primeSpectrumDef_38 n M j).indicator L v =
      idealNormIdealDiscrDef (primeSpectrumDef_38 n M j) * finrank ℚ F := by
    rw [h_step_hyp_44462 _ h_step_hyp_36616, div_mul_cancel₀ _ hd.ne']
  have hsub := witt_subspace_le_lem_912 x
  have hmid : logarithmicRadical x ≤ log n + idealNormIdealDiscrDef (primeSpectrumDef_66 n j) +
      idealNormIdealDiscrDef (primeSpectrumDef_38 n M j) + (1 / 3 + 1 / M) * ht x + 1 / 2 * (ht x + log 2) := by
    rw [h_step_hyp_15220, div_le_iff₀ hd]
    have h_eq_hyp_9622 := mul_le_mul_of_nonneg_left hsub hd.le
    nlinarith
  have log_height_le_lem_26 : ht x ≤ ht j + log 1728 := by
    have h := log_le_of_inf_place_lem_20 j (n := 1728) (by norm_num)
    push_cast at h
    exact h
  have hc : (0 : ℝ) ≤ 5 / 6 + 1 / M := by positivity
  have hmul := mul_le_mul_of_nonneg_left log_height_le_lem_26 hc
  have h_lt_hyp_2078 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast hM
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ log 1728 := log_nonneg (by norm_num)
  have h_step_hyp_53464 := mul_le_mul_of_nonneg_right h_lt_hyp_2078 h_ne_zero_hyp_608
  have diff_on_diff_exists_lem_8 : 3 * log 2 ≤ log 1728 := by
    have h := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 ≤ 1728)
    rwa [log_pow] at h
  nlinarith

end WittSubspaceNs102
