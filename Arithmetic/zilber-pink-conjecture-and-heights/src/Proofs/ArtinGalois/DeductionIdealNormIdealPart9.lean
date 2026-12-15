import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionGaloisFinrankLog
import Proofs.CoreArithmetic.DeductionDiscrLogAbs
import Proofs.ArtinGalois.DeductionIdealNormIdealPart5
import Proofs.ArtinGalois.DeductionArtinGalois1438
import Proofs.AbelianHeights.DeductionPrimeSpectrumIdeal
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart12
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart6
import Proofs.ArtinGalois.DeductionIdealNormIdealPart4
import Proofs.ArtinGalois.DeductionFinrankPrimeLe
import Proofs.ConvexMeasure.DeductionPrimeAbsEq

namespace Deduction
namespace ConvexMeasureNs364

open NumberField IsDedekindDomain

private theorem ideal_norm_ideal_le_of_prime_spectrum_lem_24 (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := F) ⌊x⌋₊).subset
  intro v core_arithmetic_eq_lem_15176
  exact Nat.le_floor core_arithmetic_eq_lem_15176.2

private theorem prime_spectrum_ideal_abs_dvd_lem (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem abs_le_lem_632 {C T n z U A c WittSubspaceNs1172 SchemesCurvesNs650 MatrixLinearNs1928 : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - MatrixLinearNs1928 / n| ≤ C * T / n) (h_mem_hyp_3324 : U ≤ A)
    (hAU : A ≤ U + WittSubspaceNs1172 + SchemesCurvesNs650) (hB : n * WittSubspaceNs1172 + n * SchemesCurvesNs650 ≤ T / 2) :
    |c - 1 / z * MatrixLinearNs1928| ≤ (C + 1 / 2) * (1 / z) * T := by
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
    _ ≤ (C * T + T / 2) / z := by gcongr
    _ = (C + 1 / 2) * (1 / z) * T := by field_simp

private theorem artin_galois_le_lem_222 {n WittSubspaceNs1172 SchemesCurvesNs650 coreArithmeticDef_1968 lE matrixLinearDef_1608 N T matrixLinearDef_900 ℓ lx : ℝ} (hB1 : WittSubspaceNs1172 ≤ coreArithmeticDef_1968 * matrixLinearDef_1608)
    (hN : N = coreArithmeticDef_1968 * n) (hn : 0 ≤ n) (hsx : 31 ≤ matrixLinearDef_1608) (h_le_hyp_12796 : 0 ≤ N)
    (val_fld_2436 : SchemesCurvesNs650 * matrixLinearDef_900 ≤ lE) (hdisc : n * lE ≤ ℓ) (h_le_hyp_298 : 0 ≤ SchemesCurvesNs650) (hlg : 0.69 < matrixLinearDef_900)
    (hℓ : 0 ≤ ℓ) (h_step_hyp_15620 : 6.2 ≤ lx) (hT : T = matrixLinearDef_1608 * (ℓ + N * lx)) :
    n * WittSubspaceNs1172 + n * SchemesCurvesNs650 ≤ T / 2 := by
  have h1 : n * WittSubspaceNs1172 ≤ matrixLinearDef_1608 * N := by rw [hN]; nlinarith
  have h2 : n * SchemesCurvesNs650 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn h_le_hyp_298]
  have h3 : 0 ≤ matrixLinearDef_1608 * N := mul_nonneg (by linarith) h_le_hyp_12796
  have h4 : matrixLinearDef_1608 * N * 6.2 ≤ matrixLinearDef_1608 * N * lx := by nlinarith
  have h5 : 31 * ℓ ≤ matrixLinearDef_1608 * ℓ := by nlinarith
  rw [hT]
  nlinarith

open ArtinGaloisNs2122 in
private theorem finrank_log_le_of_galois_lem {C : ℝ} (h : GaloisFinrankLogStruct C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx0 : 1000 ≤ x) :
    |(IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) - cardNcardAbsDef σ * MatrixLinearNs1928 x| ≤
      (C + 1 / 2) * cardNcardAbsDef σ * √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) := by
  have hx : 2 ≤ x := by linarith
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
  have h_finite_hyp_144 : CoreArithmeticNs2740.Finite := ideal_norm_ideal_le_of_prime_spectrum_lem_24 _ _ x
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
        ((ideal_norm_ideal_le_of_prime_spectrum_lem_24 E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (prime_spectrum_ideal_abs_dvd_lem E)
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
  have h_step_hyp_15620 : 6.2 ≤ Real.log x := by
    have e : Real.log ((2 : ℝ) ^ 9) = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have : Real.log ((2 : ℝ) ^ 9) ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsx : 31 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h_le_hyp_12796 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) with hT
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
  have hB : (n : ℝ) * h_step_hyp_24226.ncard + n * h_step_hyp_25726.ncard ≤ T / 2 :=
    artin_galois_le_lem_222 hB1 h_ne_zero_hyp_354 hnR.le hsx h_le_hyp_12796 val_fld_2436 hdisc (Nat.cast_nonneg _) h_log_eq_hyp_6 hℓ h_step_hyp_15620 hT
  rw [h_eq_hyp_8974]
  have hgoal : (C + 1 / 2) * (1 / (z : ℝ)) * √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) =
      (C + 1 / 2) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact abs_le_lem_632 hnR h_mem_hyp_2100 hcz habs h_ncard_le_hyp_16 h_ncard_le_hyp_24 hB

open ArtinGaloisNs2122 in
private theorem combinatorics_graph_prop_of_diff_on_diff_lem_2 {C : ℝ} (hC : 3 / 2 ≤ C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx : 2 ≤ x) (hx' : x ≤ 1000) :
    |(IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) - cardNcardAbsDef σ * MatrixLinearNs1928 x| ≤
      (C + 1 / 2) * cardNcardAbsDef σ * √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) := by
  have hcd : 0 ≤ cardNcardAbsDef σ := by unfold cardNcardAbsDef; positivity
  have hN1 : (1 : ℝ) ≤ Module.finrank ℚ L :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hℓ : 0 ≤ discrLogAbsDef L := discr_log_abs_le_lem_20 L
  have hP := log_prime_card_le_lem x hx (by linarith)
  have h_step_hyp_51620 := finrank_prime_card_le_lem σ x (by linarith)
  have h_eq_hyp_4546 := log_le_lem_530 x hx (by linarith)
  have h_le_hyp_9438 : 0 ≤ MatrixLinearNs1928 x := by
    unfold MatrixLinearNs1928
    apply intervalIntegral.integral_nonneg hx
    intro u hu
    have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    positivity
  have hc0 : (0 : ℝ) ≤ IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x := Nat.cast_nonneg _
  have hM : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have h_finrank_le_hyp_78 : 0 ≤ cardNcardAbsDef σ * Module.finrank ℚ L := mul_nonneg hcd (by linarith)
  have hA : (IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) ≤
      cardNcardAbsDef σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) :=
    h_step_hyp_51620.trans (mul_le_mul_of_nonneg_left hP h_finrank_le_hyp_78)
  have hB : cardNcardAbsDef σ * MatrixLinearNs1928 x ≤
      cardNcardAbsDef σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) := by
    have h1 : cardNcardAbsDef σ * MatrixLinearNs1928 x ≤ cardNcardAbsDef σ * (3 / 2 * √x * Real.log x) :=
      mul_le_mul_of_nonneg_left h_eq_hyp_4546 hcd
    nlinarith [mul_nonneg (mul_nonneg hcd hM) (sub_nonneg.mpr hN1)]
  have hR : cardNcardAbsDef σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) ≤
      (C + 1 / 2) * cardNcardAbsDef σ * √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) := by
    have e : (C + 1 / 2) * cardNcardAbsDef σ * √x * (discrLogAbsDef L + Module.finrank ℚ L * Real.log x) -
        cardNcardAbsDef σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) =
        (C + 1 / 2) * (cardNcardAbsDef σ * √x * discrLogAbsDef L) +
          (C - 1) * (cardNcardAbsDef σ * √x * Module.finrank ℚ L * Real.log x) := by ring
    have h1 : 0 ≤ cardNcardAbsDef σ * √x * discrLogAbsDef L := by positivity
    have h2 : 0 ≤ cardNcardAbsDef σ * √x * Module.finrank ℚ L * Real.log x := by positivity
    have h3 : 0 ≤ (C + 1 / 2) * (cardNcardAbsDef σ * √x * discrLogAbsDef L) :=
      mul_nonneg (by linarith) h1
    have h4 : 0 ≤ (C - 1) * (cardNcardAbsDef σ * √x * Module.finrank ℚ L * Real.log x) :=
      mul_nonneg (by linarith) h2
    linarith
  have h_le_hyp_5942 : 0 ≤ cardNcardAbsDef σ * MatrixLinearNs1928 x := mul_nonneg hcd h_le_hyp_9438
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem artin_galois_prop_lem_764 {C : ℝ} (hC : 3 / 2 ≤ C) (h : GaloisFinrankLogStruct C) :
    CoreArithmeticNs2984 (C + 1 / 2) := by
  intro K L _ _ _ _ _ _ σ x hx
  rcases le_or_gt 1000 x with h1 | h1
  · exact finrank_log_le_of_galois_lem h K L σ x h1
  · exact combinatorics_graph_prop_of_diff_on_diff_lem_2 hC K L σ x hx h1.le

end ConvexMeasureNs364
end Deduction

