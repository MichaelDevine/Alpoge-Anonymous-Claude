import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

noncomputable section

open scoped LaurentSeries
open PowerSeries Finset
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs3650

variable {R : Type} [CommRing R]

theorem coeff_lt_lem_20 (n m : ℤ) (P : PowerSeries R) :
    (single n 1 * HahnSeries.ofPowerSeries ℤ R P).coeff m = if n ≤ m then coeff (m - n).toNat P else 0 := by
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rw [show (m - n).natAbs = (m - n).toNat by omega]
  · omega

private theorem coeff_eq_lem_958 {n : ℤ} {y : R⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    y = single n 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => y.coeff (n + k)) := by
  ext m
  rw [coeff_lt_lem_20]
  split_ifs with h
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega
  · exact hy m (by omega)

private theorem diff_integral_eq_lem (n : ℤ) (c : R) : (single n c : R⸨X⸩) = c • single n 1 := by
  ext m
  erw [HahnSeries.coeff_smul]
  simp [HahnSeries.coeff_single]

theorem coeff_sum_mem_lem_108 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) (f : R⸨X⸩) {L N m : ℤ}
    (hf : ∀ n < L, f.coeff n = 0) (hm : m < N) :
    (Φ f).coeff m = ∑ n ∈ Ico L N, f.coeff n * (Φ (single n 1)).coeff m := by
  set P : R⸨X⸩ := ∑ n ∈ Ico L N, single n (f.coeff n) with hP
  have hz : ∀ k < N, (f - P).coeff k = 0 := by
    intro k hk
    rw [HahnSeries.coeff_sub, hP, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases h : k ∈ Ico L N
    · rw [Finset.sum_eq_single_of_mem k h (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show k ≠ b from fun e => h (e ▸ hb)]), sub_zero]
      rw [Finset.mem_Ico] at h
      exact hf k (by omega)
  have h1 : Φ f = Φ P + Φ (f - P) := by rw [← map_add, add_sub_cancel]
  rw [h1, HahnSeries.coeff_add, (hΦ N _ hz).1 m hm, add_zero, hP, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [diff_integral_eq_lem, core_arithmetic_eq_lem_21502]
  simp

theorem core_arithmetic_eq_lem_17188 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) :
    ∃ W V : PowerSeries R, W * V = 1 ∧ constantCoeff W = 1 ∧
      (∀ n : ℕ, Φ (single (n : ℤ) 1) = single (n : ℤ) 1 * HahnSeries.ofPowerSeries ℤ R (W ^ n)) ∧
      ∀ n : ℕ, Φ (single (-(n : ℤ)) 1) = single (-(n : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R (V ^ n) := by
  have h1 := hΦ 1 (single 1 1) (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
  have h2 := hΦ (-1) (single (-1) 1) (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
  set W : PowerSeries R := PowerSeries.mk fun k => (Φ (single 1 1)).coeff (1 + k) with h_eq_hyp_5796
  set V : PowerSeries R := PowerSeries.mk fun k => (Φ (single (-1) 1)).coeff (-1 + k) with h_step_hyp_56340
  have hu : Φ (single 1 1) = single 1 1 * HahnSeries.ofPowerSeries ℤ R W := coeff_eq_lem_958 h1.1
  have core_arithmetic_eq_lem_15176 : Φ (single (-1) 1) = single (-1) 1 * HahnSeries.ofPowerSeries ℤ R V :=
    coeff_eq_lem_958 h2.1
  have hWV : W * V = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R)
    have h : Φ (single 1 1) * Φ (single (-1) 1) = 1 := by
      rw [← map_mul, HahnSeries.single_mul_single]
      simp
    rw [hu, core_arithmetic_eq_lem_15176] at h
    rw [map_mul, map_one, ← h]
    rw [show single (1 : ℤ) (1 : R) * HahnSeries.ofPowerSeries ℤ R W *
        (single (-1) 1 * HahnSeries.ofPowerSeries ℤ R V) = (single (1 : ℤ) (1 : R) * single (-1) 1) *
        (HahnSeries.ofPowerSeries ℤ R W * HahnSeries.ofPowerSeries ℤ R V) by ring, HahnSeries.single_mul_single]
    simp
  have h_prod_ne_zero_hyp_6 : constantCoeff W = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_eq_hyp_5796, PowerSeries.coeff_mk]
    simpa using h1.2
  refine ⟨W, V, hWV, h_prod_ne_zero_hyp_6, fun n => ?_, fun n => ?_⟩
  · rw [show (single (n : ℤ) 1 : R⸨X⸩) = single 1 1 ^ n by rw [HahnSeries.single_pow]; simp, map_pow, hu,
      mul_pow, HahnSeries.single_pow, ← map_pow]
  · rw [show (single (-(n : ℤ)) 1 : R⸨X⸩) = single (-1) 1 ^ n by rw [HahnSeries.single_pow]; simp, map_pow, core_arithmetic_eq_lem_15176,
      mul_pow, HahnSeries.single_pow, ← map_pow]

theorem coeff_sum_mem_lem_22 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) {W : PowerSeries R}
    (hW : ∀ n : ℕ, Φ (single (n : ℤ) 1) = single (n : ℤ) 1 * HahnSeries.ofPowerSeries ℤ R (W ^ n))
    (P : PowerSeries R) (n : ℕ) :
    (Φ (HahnSeries.ofPowerSeries ℤ R P)).coeff n =
      coeff n (∑ k ∈ range (n + 1), C (coeff k P) * (X * W) ^ k) := by
  have hP : ∀ m < (0 : ℤ), (HahnSeries.ofPowerSeries ℤ R P).coeff m = 0 := fun m hm => by
    rw [PowerSeries.coeff_coe]
    simp [hm]
  rw [coeff_sum_mem_lem_108 hΦ _ hP (show (n : ℤ) < n + 1 by omega), map_sum]
  refine Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun k : ℕ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro k _
    simp
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    rw [hW, coeff_lt_lem_20, PowerSeries.coeff_coe, Int.natAbs_natCast, mul_pow, ← mul_assoc]
    simp only [Int.toNat_natCast, show ¬((j : ℤ) < 0) by omega, show (j : ℤ) ≤ n by omega, ↓reduceIte]
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [show j ≤ n by omega, show ((n : ℤ) - j).toNat = n - j by omega, ↓reduceIte]

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs3650
