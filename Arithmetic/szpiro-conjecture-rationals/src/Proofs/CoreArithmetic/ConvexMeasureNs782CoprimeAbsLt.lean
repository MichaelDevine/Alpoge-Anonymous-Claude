module

public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

private theorem coprime_abs_lt_lem {u v : ℤ} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : 0 < v) (hw : u + v ≠ 0)
    (huv : IsCoprime u v) {p : ℕ × ℕ}
    (hp : p = if 0 < u then (u.natAbs, v.natAbs)
      else if 0 < u + v then ((u + v).natAbs, u.natAbs) else (v.natAbs, (u + v).natAbs)) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      ((p.1 : ℤ) + p.2) = max (max |u| v) |u + v| ∧
      (p.1 : ℤ) * p.2 * (p.1 + p.2) = |u| * v * |u + v| := by
  obtain ⟨a, b, hab⟩ := huv
  split_ifs at hp with h₁ h₂ <;> subst hp
  · refine ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_pos h₁, abs_of_pos core_arithmetic_eq_lem_15176,
        abs_of_pos (by omega : 0 < u + v)]
    omega
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b, a - b, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos h₂]
    · omega
    · ring
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b - a, a, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos core_arithmetic_eq_lem_15176,
        abs_of_neg (by omega : u + v < 0)]
    · omega
    · ring

theorem core_arithmetic_eq_lem_6534 : IsCoprimeNeZeroPred6 := by
  intro A B hA hB hD
  have h4 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have h_eq_hyp_3496 : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hg : 0 < convexMeasureDef_674 A B := Nat.gcd_pos_of_pos_left _ (by positivity)
  have h_ne_zero_hyp_186 : (0 : ℤ) < convexMeasureDef_674 A B := by exact_mod_cast hg
  have h_sum_le_hyp_20 : (convexMeasureDef_674 A B : ℤ) ∣ 4 * A ^ 3 := Int.natCast_dvd.mpr (h4 ▸ Nat.gcd_dvd_left _ _)
  have h_step_hyp_38314 : (convexMeasureDef_674 A B : ℤ) ∣ 27 * B ^ 2 := Int.natCast_dvd.mpr (h_eq_hyp_3496 ▸ Nat.gcd_dvd_right _ _)
  have hu : convexMeasureDef_626 A B * convexMeasureDef_674 A B = 4 * A ^ 3 := Int.ediv_mul_cancel h_sum_le_hyp_20
  have core_arithmetic_eq_lem_15176 : convexMeasureDef_720 A B * convexMeasureDef_674 A B = 27 * B ^ 2 := Int.ediv_mul_cancel h_step_hyp_38314
  have hw : (convexMeasureDef_626 A B + convexMeasureDef_720 A B) * convexMeasureDef_674 A B = wittSubspaceDef_222 A B := by
    rw [add_mul, hu, core_arithmetic_eq_lem_15176, wittSubspaceDef_222]
  have hcop : IsCoprime (convexMeasureDef_626 A B) (convexMeasureDef_720 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, convexMeasureDef_626, convexMeasureDef_720, Int.gcd_div h_sum_le_hyp_20 h_step_hyp_38314, Int.gcd, h4, h_eq_hyp_3496,
      Int.natAbs_natCast]
    exact Nat.div_self hg
  have val_fld_2436 : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (pow_ne_zero 2 hB).symm
  have h_lt_hyp_1372 : 0 < convexMeasureDef_720 A B := by nlinarith
  have hu0 : convexMeasureDef_626 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hu
    exact hA (by simpa using hu.symm)
  have hw0 : convexMeasureDef_626 A B + convexMeasureDef_720 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hw
    exact hD hw.symm
  obtain ⟨ha, hb, hab, hsum, mvpoly_poly_tot_deg_le_lem_206⟩ := coprime_abs_lt_lem (p := IsConvexMeasureLtPred52 A B) hu0 h_lt_hyp_1372 hw0 hcop rfl
  have norm_sum_le_lem_4 : |convexMeasureDef_626 A B| * convexMeasureDef_674 A B = 4 * |A| ^ 3 := by
    rw [← abs_of_pos h_ne_zero_hyp_186, ← abs_mul, hu, abs_mul, abs_pow]
    norm_num
  have ev : convexMeasureDef_720 A B * convexMeasureDef_674 A B = 27 * |B| ^ 2 := by rw [core_arithmetic_eq_lem_15176, sq_abs]
  have primeSpectrumIdealPrimeSpectrumDef_10 : |convexMeasureDef_626 A B + convexMeasureDef_720 A B| * convexMeasureDef_674 A B = |wittSubspaceDef_222 A B| := by
    rw [← abs_of_pos h_ne_zero_hyp_186, ← abs_mul, hw]
  refine ⟨ha, hb, hab, ?_, ?_⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;> push_cast
  · rw [hsum, max_mul_of_nonneg _ _ h_ne_zero_hyp_186.le, max_mul_of_nonneg _ _ h_ne_zero_hyp_186.le, norm_sum_le_lem_4, ev, primeSpectrumIdealPrimeSpectrumDef_10]
  · calc _ = (|convexMeasureDef_626 A B| * convexMeasureDef_674 A B) * (convexMeasureDef_720 A B * convexMeasureDef_674 A B) *
          (|convexMeasureDef_626 A B + convexMeasureDef_720 A B| * convexMeasureDef_674 A B) := by rw [mvpoly_poly_tot_deg_le_lem_206]; ring
      _ = _ := by rw [norm_sum_le_lem_4, ev, primeSpectrumIdealPrimeSpectrumDef_10]

end Corollaries.ConvexMeasureNs782
