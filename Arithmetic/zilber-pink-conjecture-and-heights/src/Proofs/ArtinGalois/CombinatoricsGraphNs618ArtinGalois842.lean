module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart77
public import Proofs.CoreArithmetic.AnalyticZeroFreeSqrtLe106
public import Proofs.CoreArithmetic.CoreArithmeticNs1420CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def artinGaloisDef_842 (Y : ℕ) (S : ℝ) : ℕ := ⌊w.cardDef_120 Y * S⁻¹ ^ 200⌋₊

def cardDef_68 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

def logDef_14 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * artinGaloisDef_72 (w.cardDef_68 S P n Y N') (2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N') + 2)

def IsCardLePred22 (Y : ℕ) (S : ℝ) : ℝ :=
  (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 * S⁻¹ ^ 300 * w.cardDef_120 Y / w.artinGaloisDef_842 Y S

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_card_lem_50 {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ^ 10 ≤ S)
    (hc1 : 100 ≤ w.artinGaloisDef_1328) (core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (h_step_hyp_49020 : Y < P)
    (h_step_hyp_23138 : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N')) + 1 ≤ S) ∧
    (1 ≤ w.artinGaloisDef_842 Y S ∧ k ≤ w.artinGaloisDef_842 Y S ∧ 2 * w.artinGaloisDef_842 Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S ≤ w.cardDef_120 Y ∧ (2 * w.artinGaloisDef_1328 ^ 3 * w.artinGaloisDef_842 Y S) ^ Fintype.card w.D < P ∧ 2 * w.artinGaloisDef_1328 * w.cardDef_120 Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' ∧ CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' ≤ 1 / 8 ∧
      CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.cardDef_68 S P n Y N' ∧ w.cardDef_68 S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.logDef_14 S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (CoreArithmeticNs2884.logSqrtDef_10 S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.logDef_14 S P n Y N' + CoreArithmeticNs2884.sqrt_le_lem_166 S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.IsCardLePred22 Y S ∧ w.IsCardLePred22 Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.IsCardLePred22 Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.artinGaloisDef_842 Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.artinGaloisDef_842 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have coreArithmeticDef_776 : w.artinGaloisDef_842 Y S = ⌊w.cardDef_120 Y * S⁻¹ ^ 200⌋₊ := rfl
  have h_step_hyp_22512 : w.cardDef_68 S P n Y N' = 4 * CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.logDef_14 S P n Y N' = 2 * Real.sqrt (3 * w.cardDef_68 S P n Y N' ^ ((3 : ℝ) / 4) +
      w.cardDef_68 S P n Y N' * (2 * Real.log ((Y : ℝ) * w.cardDef_12 Y N') + 2)) := rfl
  have h_step_hyp_7094 : w.IsCardLePred22 Y S = (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 * S⁻¹ ^ 300 * w.cardDef_120 Y / w.artinGaloisDef_842 Y S := rfl
  have core_arithmetic_le_lem_5014 : w.cardDef_12 Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have coreArithmeticDef_1504 : w.cardDef_120 Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold CombinatoricsGraphNs232.cardDef_120; rw [one_div]
  generalize w.logDef_14 S P n Y N' = η at *
  generalize w.IsCardLePred22 Y S = ζ at *
  generalize w.cardDef_68 S P n Y N' = τ at *
  generalize w.artinGaloisDef_842 Y S = H at *
  generalize w.cardDef_12 Y N' = M at *
  generalize w.cardDef_120 Y = r at *
  generalize w.artinGaloisDef_1328 = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have core_arithmetic_exists_lem_828 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_mem_hyp_4368 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have val_fld_6544 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have h_le_hyp_3708 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1284
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ h_le_hyp_3708 (by omega)).trans hY
  have h_step_hyp_41820 : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hSd
  have h_le_hyp_10370 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    h_step_hyp_23138.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ h_le_hyp_3708) hY'
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have h_log_le_hyp_998 : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_step_hyp_14350 : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left h_log_le_hyp_998 core_arithmetic_exists_lem_828) hlq
  obtain ⟨⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, -⟩, -, ⟨h_eq_hyp_6822, h_step_hyp_50260, -, h_le_hyp_9444⟩, ⟨h_step_hyp_8278, h_step_hyp_426, h_step_hyp_50634, h_step_hyp_39240, h_step_hyp_3006, -, -⟩,
    ⟨h_step_hyp_21828, -, h_step_hyp_3588, h_step_hyp_18872⟩, -, -⟩ := CoreArithmeticNs2884.log_sqrt_le_lem_34 hS ht' hk' hY' h_step_hyp_49020 h_le_hyp_10370 hq h_step_hyp_14350
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at h_step_hyp_41820 h_le_hyp_10370 h_step_hyp_3006 h_step_hyp_21828 h_step_hyp_3588 h_step_hyp_18872 coreArithmeticDef_776 h_step_hyp_22512 h_step_hyp_7094 ⊢
  have h_mvpoly_poly_hyp_42 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, h_mvpoly_poly_hyp_42, one_pow, one_mul]
  have h_step_hyp_8786 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have h_lt_hyp_1928 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have h_mem_hyp_1054 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have h_step_hyp_20084 : (d : ℝ) ≤ S := hd.trans h_mem_hyp_1054
  obtain ⟨⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, val_fld_2500, core_arithmetic_le_lem_4402⟩, h_le_hyp_1782, h_step_hyp_7586, h_le_hyp_10134, hr0, h_le_hyp_14564⟩ :=
    CoreArithmeticNs1420.core_arithmetic_le_lem_104 hS hu hc hc1 core_arithmetic_eq_lem_3242 ht hk hY h_step_hyp_49020 coreArithmeticDef_1504 coreArithmeticDef_776
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by linarith
  have h_step_hyp_25570 : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have h_eq_hyp_3462 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, h_step_hyp_25570, mul_one]
  have h_step_hyp_48602 := mul_le_mul_of_nonneg_right h_step_hyp_7586 (pow_nonneg hu0.le 800)
  have h_step_hyp_31808 : (Y : ℝ) < P := by exact_mod_cast h_step_hyp_49020
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [h_lt_hyp_1928 300]) h_mem_hyp_2608.le
    linarith
  have h_lt_hyp_424 : (1 : ℝ) ≤ 2 * Y := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq; rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' h_mem_hyp_2608
  have h_step_hyp_7014 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ h_le_hyp_11368 (show 5 ≠ 0 by norm_num); linarith
  have h_le_hyp_118 : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have h_le_hyp_10494 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ h_lt_hyp_424
  have h_mem_hyp_3346 : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have val_fld_4070 : (0 : ℝ) < N' := by
    have := le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_10494) hN; linarith
  have h_mem_hyp_1758 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right h_le_hyp_14564 (pow_nonneg hu0.le 1000)
    linarith
  have h_le_hyp_1980 : CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' ≤ u ^ 1000 := by
    unfold CoreArithmeticNs2884.IsPrimeSumPrimeLePred
    rw [div_le_iff₀ val_fld_4070]
    have e2 := mul_le_mul h_step_hyp_7014 h_mem_hyp_3346 (by positivity) (by positivity)
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) h_mem_hyp_1758
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have val_fld_1674 : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul h_mem_hyp_3346 (by linarith) (by positivity) (by positivity)
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left h_mem_hyp_1758 val_fld_4070.le
    linarith
  have h_step_hyp_39898 : Y * M ≤ (Y * N') ^ d := by rw [core_arithmetic_le_lem_5014]; exact Nat.mul_div_le _ _
  have h_le_hyp_3986 : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    have hc' : (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d := by exact_mod_cast h_step_hyp_39898
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos hc'
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨h_le_hyp_8702, h_le_hyp_14840, hη⟩ := CoreArithmeticNs1420.core_arithmetic_le_of_sqrt_lem hS hu hc hc1 hd h_step_hyp_50634 h_le_hyp_1980 (by positivity) val_fld_1674 h_le_hyp_3986 h_step_hyp_22512 eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht'
  have h_step_hyp_43844 : CoreArithmeticNs2884.sqrt_le_lem_166 S k ≤ 20 * u ^ 298 := by
    unfold CoreArithmeticNs2884.sqrt_le_lem_166
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have prop_fld_972 : 0 ≤ ζ := by
    rw [h_step_hyp_7094]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
      (pow_nonneg hu0.le _)) hr0) (Nat.cast_nonneg _)
  have hζ : ζ ≤ u ^ 30 := by
    rw [h_step_hyp_7094, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; exact mul_le_mul h_step_hyp_20084 h_mem_hyp_1054 hc0 hS0.le
    have h_le_hyp_14198 : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      have e : S ^ 2 * u ^ 100 = u ^ 98 := key 2 98
      linarith
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul h_le_hyp_14198 h_le_hyp_10134 (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have matrix_linear_eq_lem_9940 := mvpoly_poly_ideal_exists_lem_42 31 98 (by norm_num)
    have matrix_linear_eq_lem_662 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 30 1
    have matrix_linear_eq_lem_8308 : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30; linarith) (by linarith)
    rw [e1]; linarith
  have prop_fld_1940 : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have matrix_linear_eq_lem_9940 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
    linarith
  have h_step_hyp_11482 : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := mvpoly_poly_ideal_exists_lem_42 31 300 (by norm_num)
      have e2 := mvpoly_poly_ideal_exists_lem_42 31 800 (by norm_num)
      have matrix_linear_eq_lem_9940 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 30 1
      have matrix_linear_eq_lem_662 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have matrix_linear_eq_lem_9940 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := polynomial_rings_eq_of_mvpoly_poly_lem_560 16 10
    have matrix_linear_eq_lem_662 := pow_pos hu0 16
    have matrix_linear_eq_lem_8308 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [matrix_linear_eq_lem_8308]
    linarith
  have h_sum_hyp_234 : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have h_le_hyp_916 : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have matrix_linear_eq_lem_9940 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
      have matrix_linear_eq_lem_662 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right h_le_hyp_916 (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := mvpoly_poly_ideal_exists_lem_42 10 798 (by norm_num)
    have matrix_linear_eq_lem_9940 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := polynomial_rings_eq_of_mvpoly_poly_lem_560 8 2
    have matrix_linear_eq_lem_662 := pow_pos hu0 8
    linarith
  refine ⟨⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, ?_⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, val_fld_2500, core_arithmetic_le_lem_4402, h_step_hyp_41820⟩, ⟨h_eq_hyp_6822, h_step_hyp_50260, h_le_hyp_9444⟩,
    ⟨h_step_hyp_8278, h_step_hyp_426, h_step_hyp_50634, h_step_hyp_39240, h_step_hyp_3006, h_le_hyp_8702, h_le_hyp_14840, ?_⟩, ⟨h_step_hyp_21828, ?_, h_step_hyp_3588, h_step_hyp_18872⟩, ⟨prop_fld_972, hζ⟩, h_step_hyp_11482, h_sum_hyp_234⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := polynomial_rings_eq_of_mvpoly_poly_lem_560 70 3; have := pow_pos hu0 70
    linarith
  · have e1 := mvpoly_poly_ideal_exists_lem_42 61 73 (by norm_num)
    have e2 := mvpoly_poly_ideal_exists_lem_42 61 298 (by norm_num)
    have matrix_linear_eq_lem_9940 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 60 1
    have matrix_linear_eq_lem_8308 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have core_arithmetic_eq_lem_18972 := pow_pos hu0 60
    rw [matrix_linear_eq_lem_8308]
    linarith

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
