module
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart10
public import Proofs.WittSubspace.CorollariesInfPlaceProd
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart4
public import Proofs.ArtinGalois.CorollariesFinrankNatDegPart2

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

private noncomputable def abelianHeightsDef_566 (A B : ℤ) : ℤ[X] := X ^ 3 + C A * X + C B

private theorem abelian_heights_eq_lem_630 (A B : ℤ) :
    (abelianHeightsDef_566 A B).map (Int.castRingHom ℚ) = X ^ 3 + C (A : ℚ) * X + C (B : ℚ) := by
  simp [abelianHeightsDef_566]

private theorem separable_prop_lem_6 {a b : ℚ} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (X ^ 3 + C a * X + C b : ℚ[X]).Separable := by
  have hd : derivative (X ^ 3 + C a * X + C b : ℚ[X]) = 3 * X ^ 2 + C a := by
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X]
    simp only [Nat.cast_ofNat, zero_mul, mul_one, zero_add, add_zero]
    rw [show (C 3 : ℚ[X]) = 3 from map_ofNat C 3]
  have key : (-18 * C a * X + 27 * C b) * (X ^ 3 + C a * X + C b) +
      (6 * C a * X ^ 2 - 9 * C b * X + 4 * C a ^ 2) * (3 * X ^ 2 + C a) =
      C (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  refine ⟨C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (-18 * C a * X + 27 * C b),
    C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (6 * C a * X ^ 2 - 9 * C b * X + 4 * C a ^ 2), ?_⟩
  have hinv : C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * C (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  rw [hd]
  linear_combination C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * key + hinv

theorem log_abs_eq_lem_18 : IsArtinGaloisExistsPred260 := by
  rintro ⟨c, hc⟩
  refine ⟨|c| * (1 / Real.log 2 + 4), ?_⟩
  intro A B x y hD hxy H hA hB
  set f : ℚ[X] := (abelianHeightsDef_566 A B).map (Int.castRingHom ℚ) with h_step_hyp_24744
  have hf : f = X ^ 3 + C (A : ℚ) * X + C (B : ℚ) := abelian_heights_eq_lem_630 A B
  have h_step_hyp_14018 : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hD
  have h_step_hyp_18768 : f.Monic := by rw [hf]; monicity!
  have IsPolyCoeffNatDegLePred6 : f.natDegree = 3 := by rw [hf]; compute_degree!
  have hsq : Squarefree f := by rw [hf]; exact (separable_prop_lem_6 h_step_hyp_14018).squarefree
  have hint : ∀ i, IsIntegral ℤ (f.coeff i) := by
    intro i
    rw [h_step_hyp_24744, coeff_map, eq_intCast, ← eq_intCast (algebraMap ℤ ℚ)]
    exact isIntegral_algebraMap
  have hSI : ∀ n : ℤ, WittSubspaceNs1100 (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (n : ℚ) := by
    intro n v _
    have : (n : ℚ) = algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ) := by simp
    rw [this]
    exact v.valuation_le_one _
  have heq : (y : ℚ) ^ 2 = f.eval (x : ℚ) := by
    rw [hf]; simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]; exact_mod_cast hxy
  have h := hc ℚ (finrank_self ℚ) f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 hsq hint ∅ 2 x y rfl (hSI x) (hSI y) heq
  simp only [Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, add_zero,
    primeSpectrumIdealNormIdealDef_10, Finset.sum_empty, zero_div] at h
  rw [log_abs_le_lem_132] at h
  set L := Real.log (max H 2) with hL
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right _ _)
  have hcoeff : ∀ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i) ≤ L := by
    intro i hi
    rw [IsPolyCoeffNatDegLePred6, Finset.mem_range] at hi
    rw [h_step_hyp_24744, coeff_map, eq_intCast, log_abs_le_lem_132]
    apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _))
    apply max_le _ (le_trans one_le_two (le_max_right _ _))
    have h_le_hyp_2816 : |(A : ℝ)| ≤ max H 2 := le_trans hA (le_max_left _ _)
    have h_lt_hyp_1598 : |(B : ℝ)| ≤ max H 2 := le_trans hB (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ max H 2 := le_trans zero_le_two (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ max H 2 := le_trans one_le_two (le_max_right _ _)
    interval_cases i <;>
      simp only [abelianHeightsDef_566, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;>
      norm_num [h_le_hyp_2816, h_lt_hyp_1598, h1]
  have hsum : coeffNatDegSumDef_6 f ≤ 4 * L := by
    have := Finset.sum_le_card_nsmul _ _ _ hcoeff
    simpa [coeffNatDegSumDef_6, IsPolyCoeffNatDegLePred6] using this
  have h_step_hyp_1454 : 0 ≤ coeffNatDegSumDef_6 f := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  calc Real.log (max |(x : ℝ)| 1) ≤ c * (1 + coeffNatDegSumDef_6 f) := by simpa using h
    _ ≤ |c| * (1 + coeffNatDegSumDef_6 f) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    _ ≤ |c| * (L / Real.log 2 + 4 * L) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
        have : 1 ≤ L / Real.log 2 := (one_le_div h_log_eq_hyp_6).2 hL2
        linarith
    _ = |c| * (1 / Real.log 2 + 4) * L := by ring

end Corollaries
