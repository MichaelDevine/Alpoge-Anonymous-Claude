module
public import Proofs.ArtinGalois.AbelianHeightsIdealNormIdealPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module Height

theorem artin_galois_prop_lem_44 (h₁ : IsPrimeSpectrumFinrankExistsPred6) (h₂ : IsArtinGaloisLePred162)
    (h₃ : IsPrimeSpectrumLePred4) (h₄ : PrimeSpectrumIdealNormIdealStruct36) (h₅ : DiscrFinrankLogStruct12)
    (h₆ : IsGaloisIdealDiscrExistsPred) : IsPrimeSpectrumIdealDiscrExistsPred2 := by
  intro D d
  choose C₆ h_le_hyp_10510 using fun k : ℕ => h₆ D.factorial k
  refine ⟨∑ k ∈ Finset.range (d + 1), |C₆ k| + Real.log D.factorial, ?_⟩
  intro K L _ _ hKL hK hL S hS
  obtain ⟨L', h_mem_hyp_3192, hfin, h_finrank_le_hyp_42, hstab, hfix⟩ := h₁ K L hKL
  have : NumberField L' := { }
  have h_le_hyp_12390 : K ≤ L' := hKL.trans h_mem_hyp_3192
  obtain ⟨T, hT, h_eq_hyp_5438⟩ := h₄ K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion h_le_hyp_12390).toRingHom.toAlgebra
  have : IsGalois K L' := h₂ K L' h_le_hyp_12390 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < finrank ℚ K := Module.finrank_pos
  have h_finrank_le_hyp_126 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ h_ideal_norm_ideal_lt_hyp_12
    exact h1.trans (h_finrank_le_hyp_42.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw coeff_ne_zero_of_val_lem hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, coeff_ne_zero_of_val_lem⟩
    have h_mem_hyp_2832 : v ∉ S := fun core_arithmetic_eq_lem_15176 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ core_arithmetic_eq_lem_15176, rfl⟩)
    have h_step_hyp_43026 : v ∉ T := fun core_arithmetic_eq_lem_15176 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ core_arithmetic_eq_lem_15176, rfl⟩)
    have h_ideal_eq_hyp_44 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h_step_hyp_43026 (hT v h)
    exact h₃ K L' h_le_hyp_12390 hstab v (hfix v (hS v h_mem_hyp_2832 h_ideal_eq_hyp_44))
  have key := h_le_hyp_10510 (finrank ℚ K) K L' rfl h_finrank_le_hyp_126 ((S ∪ T).image (·.asIdeal)) hunr
  have h_sum_mem_hyp_36 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have h_log_sum_mem_hyp_2 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion h_mem_hyp_3192).toRingHom.toAlgebra
    exact h₅ L L'
  have hC : C₆ (finrank ℚ K) ≤ ∑ k ∈ Finset.range (d + 1), |C₆ k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C₆ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast h_ideal_norm_ideal_lt_hyp_12
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) * ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_sum_mem_hyp_36.trans h_log_sum_mem_hyp_2) (by positivity)
  have h_eq_hyp_6708 : idealNormIdealDiscrDef K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [idealNormIdealDiscrDef]
    field_simp
    ring
  linarith

theorem artin_galois_prop_lem_264 (hT : IsLogHeightDiscrFinrankExistsPred26) (hA : IsPrimeSpectrumFinrankExistsPred)
    (hB : IsPrimeSpectrumIdealDiscrExistsPred2) : IsPrimeSpectrumFinrankExistsPred2 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, h_step_hyp_8726⟩ := hT (8 * g) ε hε
  refine ⟨8 * M₁, by positivity, dvd_mul_right 8 M₁, fun M hM hdvd d => ?_⟩
  have h_dvd_hyp_98 : 8 ∣ M := (dvd_mul_right 8 M₁).trans hdvd
  have h1 : M₁ ∣ M := (dvd_mul_left M₁ 8).trans hdvd
  obtain ⟨D, hD⟩ := hA g M hM h_dvd_hyp_98 d
  obtain ⟨CoreArithmeticNs2008, hCB⟩ := hB D d
  choose IsMatrixLinearEqPred1664 h_step_hyp_23234 using h_step_hyp_8726 M hM h1
  refine ⟨D, (8 * g + ε) * CoreArithmeticNs2008 + ∑ k ∈ Finset.range (D + 1), |IsMatrixLinearEqPred1664 k|, ?_⟩
  intro K _ X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, h_le_hyp_1704, hfac, core_arithmetic_prop_lem_2620⟩ := hD K X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_le_hyp_1704, hfac, ?_⟩
  have hθ := h_step_hyp_23234 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hCB K L hKL hK h_le_hyp_1704 S core_arithmetic_prop_lem_2620
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_hyp_53510 : IsMatrixLinearEqPred1664 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D + 1), |IsMatrixLinearEqPred1664 k| := by
    have a : IsMatrixLinearEqPred1664 (finrank ℚ L) / finrank ℚ L ≤ |IsMatrixLinearEqPred1664 (finrank ℚ L)| / finrank ℚ L :=
      div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have b : |IsMatrixLinearEqPred1664 (finrank ℚ L)| / finrank ℚ L ≤ |IsMatrixLinearEqPred1664 (finrank ℚ L)| := div_le_self (abs_nonneg _) matrix_linear_le_lem_796
    have c : |IsMatrixLinearEqPred1664 (finrank ℚ L)| ≤ ∑ k ∈ Finset.range (D + 1), |IsMatrixLinearEqPred1664 k| :=
      Finset.single_le_sum (f := fun k => |IsMatrixLinearEqPred1664 k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_hyp_1704))
    linarith
  have IsSumExistsPred28 : (0 : ℝ) ≤ 8 * g + ε := by positivity
  have h_step_hyp_27092 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + ε) * (Real.log |(discr L : ℝ)| / finrank ℚ L) + IsMatrixLinearEqPred1664 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc IsSumExistsPred28
  nlinarith

theorem artin_galois_prop_lem_1460 (hT : IsLogHeightDiscrFinrankExistsPred26) (hA : IsPrimeSpectrumFinrankExistsPred)
    (h₁ : IsPrimeSpectrumFinrankExistsPred6) (h₂ : IsArtinGaloisLePred162) (h₃ : IsPrimeSpectrumLePred4)
    (h₄ : PrimeSpectrumIdealNormIdealStruct36) (h₅ : DiscrFinrankLogStruct12) (h₆ : IsGaloisIdealDiscrExistsPred) :
    IsPrimeSpectrumFinrankExistsPred2 :=
  artin_galois_prop_lem_264 hT hA (artin_galois_prop_lem_44 h₁ h₂ h₃ h₄ h₅ h₆)

end Arithmetic2.AbelianHeights
