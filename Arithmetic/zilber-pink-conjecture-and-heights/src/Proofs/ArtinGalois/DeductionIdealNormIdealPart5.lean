import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionGaloisFinrankLog
import Proofs.CoreArithmetic.DeductionDiscrLogAbs
import Proofs.ArtinGalois.DeductionArtinGalois1438
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart12
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart6
import Proofs.ArtinGalois.DeductionIdealNormIdealPart4
import Proofs.AbelianHeights.DeductionPrimeSpectrumIdeal
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2

namespace Deduction

open NumberField IsDedekindDomain ArtinGaloisNs2122

noncomputable section

private theorem ideal_norm_ideal_le_of_prime_spectrum_lem_40 (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := F) ⌊x⌋₊).subset
  intro v core_arithmetic_eq_lem_15176
  exact Nat.le_floor core_arithmetic_eq_lem_15176.2

private theorem prime_spectrum_ideal_abs_dvd_lem_2 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem abs_le_lem_510 {C T n z U A c WittSubspaceNs1172 SchemesCurvesNs650 MatrixLinearNs1928 : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - MatrixLinearNs1928 / n| ≤ C * T / n) (h_mem_hyp_3324 : U ≤ A)
    (hAU : A ≤ U + WittSubspaceNs1172 + SchemesCurvesNs650) (hB1 : n * WittSubspaceNs1172 ≤ 2 * T) (val_fld_2436 : n * SchemesCurvesNs650 ≤ 2 * T) :
    |c - 1 / z * MatrixLinearNs1928| ≤ (C + 4) * (1 / z) * T := by
  have hc' : c = U * n / z := by rw [eq_div_iff hz.ne']; linarith
  have hsplit : c - 1 / z * MatrixLinearNs1928 = (n / z) * (U - MatrixLinearNs1928 / n) := by rw [hc']; field_simp
  have hdiff : |U - A| ≤ WittSubspaceNs1172 + SchemesCurvesNs650 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have h_eq_hyp_322 : |U - MatrixLinearNs1928 / n| ≤ C * T / n + (WittSubspaceNs1172 + SchemesCurvesNs650) := by
    calc |U - MatrixLinearNs1928 / n| ≤ |U - A| + |A - MatrixLinearNs1928 / n| := abs_sub_le _ _ _
      _ ≤ (WittSubspaceNs1172 + SchemesCurvesNs650) + C * T / n := add_le_add hdiff habs
      _ = C * T / n + (WittSubspaceNs1172 + SchemesCurvesNs650) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  calc n / z * |U - MatrixLinearNs1928 / n| ≤ (n / z) * (C * T / n + (WittSubspaceNs1172 + SchemesCurvesNs650)) := by gcongr
    _ = (C * T + (n * WittSubspaceNs1172 + n * SchemesCurvesNs650)) / z := by field_simp
    _ ≤ (C * T + (2 * T + 2 * T)) / z := by gcongr
    _ = (C + 4) * (1 / z) * T := by field_simp; ring

private theorem artin_galois_le_lem_1956 {n WittSubspaceNs1172 coreArithmeticDef_1968 matrixLinearDef_1608 N T : ℝ} (hB1 : WittSubspaceNs1172 ≤ coreArithmeticDef_1968 * matrixLinearDef_1608) (hN : N = coreArithmeticDef_1968 * n)
    (hn : 0 ≤ n) (hsx : 0 ≤ matrixLinearDef_1608) (h_le_hyp_12796 : 0 ≤ N) (val_fld_6406 : matrixLinearDef_1608 * N * 0.69 ≤ T) :
    n * WittSubspaceNs1172 ≤ 2 * T := by
  have h1 : n * WittSubspaceNs1172 ≤ matrixLinearDef_1608 * N := by rw [hN]; nlinarith
  have h2 : 0 ≤ matrixLinearDef_1608 * N := mul_nonneg hsx h_le_hyp_12796
  nlinarith

private theorem artin_galois_le_lem_858 {n SchemesCurvesNs650 lE ℓ matrixLinearDef_1608 T matrixLinearDef_900 : ℝ} (val_fld_2436 : SchemesCurvesNs650 * matrixLinearDef_900 ≤ lE) (hdisc : n * lE ≤ ℓ)
    (hn : 0 ≤ n) (h_le_hyp_298 : 0 ≤ SchemesCurvesNs650) (hlg : 0.69 < matrixLinearDef_900) (val_fld_5822 : matrixLinearDef_1608 * ℓ ≤ T) (hsx : 1 ≤ matrixLinearDef_1608)
    (hℓ : 0 ≤ ℓ) : n * SchemesCurvesNs650 ≤ 2 * T := by
  have h1 : n * SchemesCurvesNs650 * matrixLinearDef_900 ≤ ℓ := by nlinarith
  have h2 : n * SchemesCurvesNs650 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn h_le_hyp_298]
  nlinarith

theorem artin_galois_prop_lem_1198 {C : ℝ} (hC : 0 ≤ C) (h : GaloisFinrankLogStruct C) :
    CoreArithmeticNs2984 (C + 4) := by
  intro K L _ _ _ _ _ _ σ x hx
  have hab := h (artinGaloisDef_1438 σ) L (artin_galois_eq_lem_6368 σ) (primeSpectrumDef_8 σ) x hx
  set E := artinGaloisDef_1438 σ with hE
  set n : ℕ := orderOf σ with hn
  set z : ℕ := Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) with hz
  set U : ℕ := (IsPrimeSpectrumIdealNormIdealLePred10 σ x).ncard with hU
  set CoreArithmeticNs2740 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w ∈ primeSpectrumGaloisDef (primeSpectrumDef_8 σ) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x} with hS2
  set h_step_hyp_24226 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧ ¬ (Ideal.absNorm w.asIdeal).Prime} with h_step_hyp_8864
  set h_step_hyp_25726 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | w.asIdeal ∣ differentIdeal ℤ (𝓞 E)} with h_step_hyp_21774
  have hA : IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef (primeSpectrumDef_8 σ)) x = CoreArithmeticNs2740.ncard := rfl
  have h_ideal_norm_ideal_hyp_2 : U * n = z * IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x := card_ncard_eq_lem σ x
  have hnpos : 0 < n := orderOf_pos σ
  have hzpos : 0 < z := Nat.card_pos
  have h_finite_hyp_144 : CoreArithmeticNs2740.Finite := ideal_norm_ideal_le_of_prime_spectrum_lem_40 _ _ x
  have h_mem_hyp_3324 : U ≤ CoreArithmeticNs2740.ncard := by
    rw [hU, ← (artin_galois_prop_lem_554 σ x).ncard_image]
    apply Set.ncard_le_ncard _ h_finite_hyp_144
    rintro _ ⟨Q, hQ, rfl⟩
    exact ideal_norm_ideal_abs_le_lem σ x hQ
  have hAU : CoreArithmeticNs2740.ncard ≤ U + h_step_hyp_24226.ncard + h_step_hyp_25726.ncard := by
    have hsub : CoreArithmeticNs2740 ⊆ (primeSpectrumDef_26 E '' IsPrimeSpectrumIdealNormIdealLePred10 σ x ∪ h_step_hyp_24226) ∪ h_step_hyp_25726 := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, h_mem_hyp_2872⟩ := ideal_norm_ideal_exists_of_prime_spectrum_lem_2 w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, h_mem_hyp_2872⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((primeSpectrumDef_26 E '' IsPrimeSpectrumIdealNormIdealLePred10 σ x ∪ h_step_hyp_24226) ∪ h_step_hyp_25726).Finite :=
      (((artin_galois_eq_lem_6370 σ x).image _).union
        ((ideal_norm_ideal_le_of_prime_spectrum_lem_40 E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (prime_spectrum_ideal_abs_dvd_lem_2 E)
    calc CoreArithmeticNs2740.ncard ≤ ((primeSpectrumDef_26 E '' IsPrimeSpectrumIdealNormIdealLePred10 σ x ∪ h_step_hyp_24226) ∪ h_step_hyp_25726).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (primeSpectrumDef_26 E '' IsPrimeSpectrumIdealNormIdealLePred10 σ x ∪ h_step_hyp_24226).ncard + h_step_hyp_25726.ncard := Set.ncard_union_le _ _
      _ ≤ (primeSpectrumDef_26 E '' IsPrimeSpectrumIdealNormIdealLePred10 σ x).ncard + h_step_hyp_24226.ncard + h_step_hyp_25726.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ U + h_step_hyp_24226.ncard + h_step_hyp_25726.ncard := by
          gcongr; exact Set.ncard_image_le (artin_galois_eq_lem_6370 σ x)
  have hB1 : (h_step_hyp_24226.ncard : ℝ) ≤ Module.finrank ℚ E * √x :=
    prime_spectrum_ideal_norm_ideal_le_lem_8 E x (by linarith)
  have val_fld_2436 : (h_step_hyp_25726.ncard : ℝ) * Real.log 2 ≤ discrLogAbsDef E := prime_spectrum_ideal_log_le_lem_2 E
  have h_eq_hyp_8974 : cardNcardAbsDef σ = 1 / (z : ℝ) := card_eq_lem_310 σ
  have h_step_hyp_11640 : cardNcardAbsDef (primeSpectrumDef_8 σ) = 1 / (n : ℝ) := by
    rw [card_eq_lem_338 (artin_galois_eq_lem_6368 σ), finrank_card_eq_lem_12]
  have h_ne_zero_hyp_354 : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ E * n := by
    rw [finrank_eq_lem_26 σ]; push_cast; ring
  have hdisc : (n : ℝ) * discrLogAbsDef E ≤ discrLogAbsDef L := by
    have := finrank_le_lem_306 E L
    rwa [galois_finrank_card_eq_lem_2] at this
  have hℓ : 0 ≤ discrLogAbsDef L := discr_log_abs_le_lem_20 L
  have h_log_eq_hyp_6 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_log_hyp_534 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have h_le_hyp_12796 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) with hT
  have val_fld_5822 : √x * discrLogAbsDef L ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg h_le_hyp_12796 (le_trans (Real.log_nonneg (by norm_num)) h_log_hyp_534)]
  have val_fld_6406 : √x * Module.finrank ℚ L * 0.69 ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) h_le_hyp_12796]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h_mem_hyp_2100 : (0 : ℝ) < z := by exact_mod_cast hzpos
  have habs : |(CoreArithmeticNs2740.ncard : ℝ) - MatrixLinearNs1928 x / n| ≤ C * T / n := by
    have e1 : cardNcardAbsDef (primeSpectrumDef_8 σ) * MatrixLinearNs1928 x = MatrixLinearNs1928 x / n := by rw [h_step_hyp_11640]; ring
    have e2 : C * cardNcardAbsDef (primeSpectrumDef_8 σ) * √x *
        (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) = C * T / n := by rw [h_step_hyp_11640, hT]; ring
    rw [← hA, ← e1, ← e2]; exact hab
  have h_ncard_le_hyp_16 : (U : ℝ) ≤ CoreArithmeticNs2740.ncard := by exact_mod_cast h_mem_hyp_3324
  have h_ncard_le_hyp_24 : (CoreArithmeticNs2740.ncard : ℝ) ≤ U + h_step_hyp_24226.ncard + h_step_hyp_25726.ncard := by exact_mod_cast hAU
  have hcz : (IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) * z = U * n := by
    have : (U : ℝ) * n = z * IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x := by exact_mod_cast h_ideal_norm_ideal_hyp_2
    linarith
  have h_sqrt_ncard_le_hyp : (n : ℝ) * h_step_hyp_24226.ncard ≤ 2 * T := artin_galois_le_lem_1956 hB1 h_ne_zero_hyp_354 hnR.le (Real.sqrt_nonneg x) h_le_hyp_12796 val_fld_6406
  have h_ncard_le_hyp_20 : (n : ℝ) * h_step_hyp_25726.ncard ≤ 2 * T :=
    artin_galois_le_lem_858 val_fld_2436 hdisc hnR.le (Nat.cast_nonneg _) h_log_eq_hyp_6 val_fld_5822 hsx hℓ
  rw [h_eq_hyp_8974]
  have hgoal : (C + 4) * (1 / (z : ℝ)) * √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) =
      (C + 4) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact abs_le_lem_510 hC hnR h_mem_hyp_2100 hcz habs h_ncard_le_hyp_16 h_ncard_le_hyp_24 h_sqrt_ncard_le_hyp h_ncard_le_hyp_20

theorem artin_galois_prop_lem_2796 {C : ℝ} (hC : 0 ≤ C) (h : GaloisIdealNormIdealStruct2 C) :
    CoreArithmeticNs3076 C := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨w, hw, hp, hd, hle⟩ := h (artinGaloisDef_1438 σ) L (artin_galois_eq_lem_6368 σ) (primeSpectrumDef_8 σ) hn
  have hd' := ideal_dvd_of_prime_spectrum_ideal_norm_lem (L := L) w hd
  obtain ⟨Q, hQ, h_mem_hyp_2872⟩ := ideal_norm_ideal_exists_of_prime_spectrum_lem_2 w hw hp hd'
  have hnorm := ideal_norm_ideal_eq_of_prime_spectrum_lem_16 hQ
  rw [h_mem_hyp_2872] at hnorm
  refine ⟨primeSpectrumDef_26 K Q, ⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, ?_, ?_⟩
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K))).Prime
    rw [← hnorm]; exact hp
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ C * discrLogAbsDef L ^ 2
    rw [← hnorm]; exact hle

end

end Deduction
