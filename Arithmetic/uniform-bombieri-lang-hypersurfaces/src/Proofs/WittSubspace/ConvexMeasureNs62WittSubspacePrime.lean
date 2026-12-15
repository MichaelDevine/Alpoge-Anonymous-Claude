module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.WittSubspace.CorollariesWittSubspace34
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticNotPart2

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement Corollaries NumberField Real Module

theorem witt_subspace_prop_of_prime_mono_lem (h_step_hyp_41266 : IsDiscrFinrankPrimeLePred2) (h_step_hyp_53560 : DiscrFinrankAbsStruct2)
    (h_step_hyp_12804 : PrimeStruct60) (h_step_hyp_50236 : PrimeStruct44) (h_step_hyp_44924 : FinrankPrimeStruct (10 ^ 700) 120)
    (h_le_hyp_12420 : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      5 ≤ p → IsAbelianHeightsExistsPred46 W p →
        ¬ IsMatrixZmodExistsPred4 W p ∧ IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80)
    {A B : ℕ → ℕ} (h_mono_hyp_2 : Monotone A) (hA : ∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ ArtinGaloisNs1958 d (1 / 6) (A d))
    (hB : FinrankStruct136 B) {K : Type} [Field K] [NumberField K] (V : WeierstrassCurve K) (p d : ℕ)
    (hV : IsArtinGaloisNeZeroPred4 V p) (hp : p.Prime) (h_det_mem_hyp : finrank ℚ K ≤ d)
    (hpd : 1000 * B (60 * d ^ 2) + A d ^ 600 < p) : False := by
  obtain ⟨hΔ, h_step_hyp_39844, -, h_step_hyp_42580⟩ := id hV
  have h_finrank_le_hyp_16 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := le_trans h_finrank_le_hyp_16 h_det_mem_hyp
  have hA1 := (hA d).1
  have h_step_hyp_37776 : 1 ≤ d ^ 7 := Nat.one_le_pow _ _ core_arithmetic_eq_lem_3242
  have h_le_hyp_1270 : 10 ^ 30 ≤ A d := le_trans (Nat.le_mul_of_pos_right _ h_step_hyp_37776) hA1
  have h_ne_zero_hyp_1938 : 0 < A d := lt_of_lt_of_le (by norm_num) h_le_hyp_1270
  have h_step_hyp_53676 : A d ≤ A d ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA2 : A d ^ 2 ≤ A d ^ 600 := pow_le_pow_right₀ h_ne_zero_hyp_1938 (by norm_num)
  have h_lt_hyp_94 : 10 ^ 30 < p := by omega
  have prop_fld_1748 : 5 ≤ p := by omega
  have h_le_hyp_14906 : 1000 ≤ p := by omega
  have h_le_hyp_13662 : 288 ^ 2 ≤ p := by omega
  have h_le_hyp_4340 : 10 ^ 40 ≤ p := by
    have h_le_hyp_4054 : (10 ^ 30) ^ 2 ≤ A d ^ 2 := Nat.pow_le_pow_left h_le_hyp_1270 2
    have : 10 ^ 40 ≤ (10 ^ 30) ^ 2 := by norm_num
    omega
  have h_le_hyp_4154 : 6 * d < p := by
    have : d ≤ d ^ 7 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_hyp_24618 : 1000 * B (60 * d ^ 2) < p := by omega
  have h_le_hyp_242 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_step_hyp_28524 : (10 : ℝ) ^ 30 * (d : ℝ) ^ 7 ≤ (A d : ℝ) := by exact_mod_cast hA1
  have h_le_hyp_9350 : (10 : ℝ) ^ 30 ≤ (A d : ℝ) := by exact_mod_cast h_le_hyp_1270
  have h_lt_hyp_902 : (A d : ℝ) ^ 600 < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left _ _) hpd)
  obtain ⟨-, h_log_hyp_282, -, h_eq_hyp_6070⟩ := core_arithmetic_le_lem_366 h_le_hyp_242 h_step_hyp_28524 h_lt_hyp_902
  have h_log_le_hyp_998 : 0 ≤ log (p : ℝ) := le_trans zero_le_one h_log_hyp_282
  obtain ⟨h_step_hyp_35416, h_step_hyp_59630⟩ := h_le_hyp_12420 K V p hΔ hp prop_fld_1748 h_step_hyp_42580
  have h_sum_eq_zero_hyp := h_step_hyp_41266 B hB K V p d hV hp h_det_mem_hyp h_le_hyp_4340 h_le_hyp_4154 h_step_hyp_24618
  have hh : 0 ≤ ht (jInv V) := log_height_le_lem_88 _
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have hD0 : 0 ≤ log |(discr K : ℝ)| := log_nonneg hD1
  have h_step_hyp_14068 : 0 ≤ log (naturalRadical (discr K).natAbs : ℝ) := by
    apply log_nonneg
    have : 0 < naturalRadical (discr K).natAbs :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast this
  have h_finrank_le_hyp_24 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast h_finrank_le_hyp_16
  have h_finrank_le_hyp_160 : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast h_det_mem_hyp
  have hdisc : log |(discr K : ℝ)| ≤
      d * log (naturalRadical (discr K).natAbs) + (d : ℝ) ^ 2 * log d := by
    refine le_trans (h_step_hyp_53560 K) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right h_finrank_le_hyp_160 h_step_hyp_14068
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) h_finrank_le_hyp_160 2)
        (log_le_log (by linarith) h_finrank_le_hyp_160) (log_nonneg h_finrank_le_hyp_24) (by positivity)
  set c : ℝ := (A (finrank ℚ K) : ℝ) * (1 + log |(discr K : ℝ)|) with hc
  have hc0 : 0 ≤ c := by positivity
  have habc : IsAbelianHeightsNeZeroPred88 K (7 / 6) c := by
    have h := discr_abs_prop_of_finrank_lem (hA (finrank ℚ K)).2
    rw [show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
    exact h
  let σ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
  have h_step_hyp_47216 := h_step_hyp_12804 K V σ p 288 hΔ (h_step_hyp_39844 σ) hp h_le_hyp_14906 (by norm_num) h_le_hyp_13662 h_step_hyp_35416
  have hη : (1 - 5 * (7 / 6 : ℝ) / 6) = 1 / 36 := by norm_num
  have hceil : ⌈(8 : ℝ) / (1 - 5 * (7 / 6 : ℝ) / 6)⌉₊ = 288 := by
    rw [hη]
    norm_num
  have h_step_hyp_57970 : (10 : ℝ) ^ 40 * (log (p : ℝ) ^ 3 + 1) ≤
      (1 - 5 * (7 / 6 : ℝ) / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hη]
    have h_step_hyp_35342 : (72 : ℝ) ≤ (A d : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_9350 2)
    have val_fld_4420 : log (p : ℝ) ^ 3 ≤ log (p : ℝ) ^ 4 := pow_le_pow_right₀ h_log_hyp_282 (by norm_num)
    have val_fld_5668 : 1 ≤ log (p : ℝ) ^ 4 := one_le_pow₀ h_log_hyp_282
    have hX : 0 ≤ (10 : ℝ) ^ 40 * log (p : ℝ) ^ 4 := by positivity
    have h_eq_hyp_1682 := mul_le_mul_of_nonneg_right h_step_hyp_35342 hX
    nlinarith
  have h_eq_hyp_5848 := h_step_hyp_50236 K (7 / 6) c (by norm_num) (by norm_num) hc0 habc (jInv V) p hp h_step_hyp_57970
    (by rw [hceil]; exact h_step_hyp_47216)
  have h_le_hyp_3772 : ht (jInv V) + 1 ≤
      3600 * (1 + (A d : ℝ) * (1 + log |(discr K : ℝ)|)) * log (p : ℝ) := by
    rw [hη] at h_eq_hyp_5848
    have hmono : (A (finrank ℚ K) : ℝ) ≤ A d := by exact_mod_cast h_mono_hyp_2 h_det_mem_hyp
    have : c ≤ (A d : ℝ) * (1 + log |(discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    calc ht (jInv V) + 1 ≤ 100 * (1 + c) * log (p : ℝ) / (1 / 36) := h_eq_hyp_5848
      _ = 3600 * (1 + c) * log (p : ℝ) := by ring
      _ ≤ _ := by gcongr
  have himage : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + ht (jInv V)) ^ 120 := by
    have h := h_step_hyp_44924 K V p hΔ h_step_hyp_39844 hp h_step_hyp_42580
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans h ?_
    gcongr
  exact core_arithmetic_not_lem_12 (p := (p : ℝ)) (A := (A d : ℝ)) (d := (d : ℝ)) h_le_hyp_242 h_step_hyp_28524 h_lt_hyp_902 hh h_le_hyp_3772
    hdisc h_sum_eq_zero_hyp h_step_hyp_59630 himage

end Corollaries.ConvexMeasureNs62
