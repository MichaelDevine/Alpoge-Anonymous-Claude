import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.MatrixLinearNs760.CoreArithmeticRingNs
open Genus

section Ring

variable {R : Type} [CommRing R]

private theorem deriv_coeff_eq_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem deriv_eq_lem_516 (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [deriv_coeff_eq_lem, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp
  · rw [if_neg h, if_neg (by omega), mul_zero]

private theorem deriv_eq_lem_260 (k : ℤ) (c : R) (g : R⸨X⸩) :
    LaurentSeries.derivative R (single k c * g) =
      single (k - 1) ((k : R) * c) * g + single k c * LaurentSeries.derivative R g := by
  ext n
  rw [HahnSeries.coeff_add, deriv_coeff_eq_lem, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, deriv_coeff_eq_lem, show n - (k - 1) = n + 1 - k by ring,
    show n - k + 1 = n + 1 - k by ring]
  push_cast
  ring

private theorem deriv_eq_lem_2 (F : PowerSeries R) :
    LaurentSeries.derivative R (HahnSeries.ofPowerSeries ℤ R F) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative (R := R) F) := by
  ext n
  rw [deriv_coeff_eq_lem, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), mul_zero]
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [if_neg (by omega), if_neg (by omega), PowerSeries.coeff_derivative,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, Int.natAbs_natCast]
    push_cast
    ring

private theorem core_arithmetic_eq_lem_2818 (f : R⸨X⸩) :
    f = single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem deriv_eq_lem_4 (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) = LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  obtain ⟨a, F, rfl⟩ : ∃ (a : ℤ) (F : PowerSeries R), f = single a 1 * HahnSeries.ofPowerSeries ℤ R F := ⟨_, _, core_arithmetic_eq_lem_2818 f⟩
  obtain ⟨b, G, rfl⟩ : ∃ (b : ℤ) (G : PowerSeries R), g = single b 1 * HahnSeries.ofPowerSeries ℤ R G := ⟨_, _, core_arithmetic_eq_lem_2818 g⟩
  have hab : (single a (1 : R) : R⸨X⸩) * single b 1 = single (a + b) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have hsum : (single (a + b - 1) (((a + b : ℤ) : R) * 1) : R⸨X⸩) =
      single (a - 1) ((a : R) * 1) * single b 1 + single a 1 * single (b - 1) ((b : R) * 1) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, show a - 1 + b = a + b - 1 by ring,
      show a + (b - 1) = a + b - 1 by ring, ← HahnSeries.single_add]
    congr 1
    push_cast
    ring
  have mvpoly_poly_tot_deg_le_lem_206 : single a (1 : R) * HahnSeries.ofPowerSeries ℤ R F * (single b 1 * HahnSeries.ofPowerSeries ℤ R G) =
      single (a + b) 1 * HahnSeries.ofPowerSeries ℤ R (F * G) := by
    rw [← hab, map_mul]
    ring
  rw [mvpoly_poly_tot_deg_le_lem_206, deriv_eq_lem_260, deriv_eq_lem_260, deriv_eq_lem_260, deriv_eq_lem_2, deriv_eq_lem_2,
    deriv_eq_lem_2, Derivation.leibniz, hsum, ← hab, smul_eq_mul, smul_eq_mul, map_add,
    map_mul (HahnSeries.ofPowerSeries ℤ R), map_mul (HahnSeries.ofPowerSeries ℤ R),
    map_mul (HahnSeries.ofPowerSeries ℤ R)]
  ring

end Ring

section Field

variable {E : Type} [Field E]

private theorem coeff_eq_zero_of_mvpoly_poly_lem_68 {a b : ℤ} {x y : E⸨X⸩} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : ∀ m < a + b, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  obtain ⟨hi, hj, hs⟩ := hij
  have ha : a ≤ mvpolyPolyAbsDef_78.1 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hi (hx _ (by omega))
  have hb : b ≤ mvpolyPolyAbsDef_78.2 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hj (hy _ (by omega))
  omega

private theorem deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 {y : E⸨X⸩} (hy : ∀ m < 0, y.coeff m = 0) :
    ∀ m < 0, (LaurentSeries.derivative E y).coeff m = 0 := by
  intro m hm
  rw [deriv_coeff_eq_lem]
  rcases (show m + 1 < 0 ∨ m + 1 = 0 by omega) with h | h
  · rw [hy _ h, mul_zero]
  · rw [h]
    simp

private def defect (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ :=
  LaurentSeries.derivative E (Φ y) - Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1))

variable {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}

private theorem sum_mem_lem_1176 (x y : E⸨X⸩) : defect Φ (x + y) = defect Φ x + defect Φ y := by
  simp only [defect, map_add]
  ring

private theorem sum_mem_lem_1642 {ι : Type} (s : Finset ι) (t : ι → E⸨X⸩) :
    defect Φ (∑ i ∈ s, t i) = ∑ i ∈ s, defect Φ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [defect]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, sum_mem_lem_1176, ih]

private theorem val_lt_lem_180 (x y : E⸨X⸩) : defect Φ (x * y) = Φ x * defect Φ y + Φ y * defect Φ x := by
  simp only [defect, map_mul, deriv_eq_lem_4, map_add]
  ring

private theorem core_arithmetic_eq_zero_lem_38 (c : E) : defect Φ (single 0 c) = 0 := by
  rw [defect, deriv_eq_lem_516, ← matrix_linear_le_lem_1900, AlgEquiv.commutes, matrix_linear_le_lem_1900,
    deriv_eq_lem_516]
  simp

private theorem core_arithmetic_eq_zero_lem_250 : defect Φ (single 1 1) = 0 := by
  rw [defect, deriv_eq_lem_516]
  simp

private theorem abs_eq_zero_lem_188 (k : ℕ) : defect Φ (single (k : ℤ) 1) = 0 := by
  induction k with
  | zero => exact core_arithmetic_eq_zero_lem_38 1
  | succ k ih =>
    rw [show (single ((k + 1 : ℕ) : ℤ) (1 : E) : E⸨X⸩) = single (k : ℤ) 1 * single 1 1 by
      rw [HahnSeries.single_mul_single, mul_one]; push_cast; rfl, val_lt_lem_180, ih, core_arithmetic_eq_zero_lem_250]
    simp

private theorem core_arithmetic_eq_zero_lem_530 (k : ℤ) (c : E) : defect Φ (single k c) = 0 := by
  have hk : defect Φ (single k 1) = 0 := by
    rcases le_or_gt 0 k with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact abs_eq_zero_lem_188 n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have h1 : (single k (1 : E) : E⸨X⸩) * single (n : ℤ) 1 = single 0 1 := by
        rw [HahnSeries.single_mul_single, mul_one, show k + n = 0 by omega]
      have h2 := congrArg (defect Φ) h1
      rw [val_lt_lem_180, abs_eq_zero_lem_188, core_arithmetic_eq_zero_lem_38, mul_zero, zero_add] at h2
      have coeff_ne_zero_of_val_lem : Φ (single (n : ℤ) 1) ≠ 0 := by
        rw [Ne, map_eq_zero_iff Φ Φ.injective]
        exact HahnSeries.single_ne_zero one_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left coeff_ne_zero_of_val_lem
  rw [show (single k c : E⸨X⸩) = single 0 c * single k 1 by rw [HahnSeries.single_mul_single, zero_add, mul_one],
    val_lt_lem_180, hk, core_arithmetic_eq_zero_lem_38]
  simp

private theorem coeff_sum_mem_lem_12 (H : PowerSeries E) (N : ℕ) :
    H = ∑ i ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff i H) * PowerSeries.X ^ i +
      PowerSeries.X ^ N * PowerSeries.mk fun i => PowerSeries.coeff (i + N) H := by
  ext m
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, PowerSeries.coeff_mk]
  by_cases hm : m < N
  · rw [if_pos hm, if_neg (by omega), add_zero]
  · rw [if_neg hm, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

variable {μ : Eˣ}

private theorem coeff_eq_zero_lem_72 (hΦ : IsCoeffEqZeroPred6 μ Φ) {n : ℤ} {y : E⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    ∀ m < n, (Φ y).coeff m = 0 :=
  (hΦ n y hy).1

private theorem coeff_eq_zero_lem_314 (hΦ : IsCoeffEqZeroPred6 μ Φ) (H : PowerSeries E) : defect Φ (H : E⸨X⸩) = 0 := by
  ext n
  rw [HahnSeries.coeff_zero]
  set N := n.toNat + 1
  set T := PowerSeries.mk fun i => PowerSeries.coeff (i + N) H
  have hsplit := congrArg (fun P : PowerSeries E => (P : E⸨X⸩)) (coeff_sum_mem_lem_12 H N)
  simp only [map_add, map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hsplit
  have hneg : ∀ m < 0, (T : E⸨X⸩).coeff m = 0 := fun m hm => by
    rw [PowerSeries.coeff_coe, if_pos hm]
  have hT : ∀ m < 0, (defect Φ (T : E⸨X⸩)).coeff m = 0 := by
    intro m hm
    have matrix_eq_zero_lem_168 : ∀ m < 0, (LaurentSeries.derivative E (Φ (single 1 1))).coeff m = 0 := by
      refine deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 fun m hm => coeff_eq_zero_lem_72 hΦ (n := 1) (fun m hm => ?_) m (by omega)
      rw [HahnSeries.coeff_single, if_neg (by omega)]
    have h1 := deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 (coeff_eq_zero_lem_72 hΦ hneg) m hm
    have h2 := coeff_eq_zero_of_mvpoly_poly_lem_68 (coeff_eq_zero_lem_72 hΦ (deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 hneg)) matrix_eq_zero_lem_168 m (by omega)
    rw [defect, HahnSeries.coeff_sub, h1, h2, sub_zero]
  have hN : ∀ m < (N : ℤ), (Φ (single (N : ℤ) 1)).coeff m = 0 :=
    coeff_eq_zero_lem_72 hΦ fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (single (1 : ℤ) (1 : E) : E⸨X⸩) ^ k = single (k : ℤ) 1 := fun k => by
    rw [HahnSeries.single_pow]
    simp
  simp only [deriv_coeff_nat_deg_le_lem_6] at hsplit
  rw [hsplit, sum_mem_lem_1176, sum_mem_lem_1642, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · rw [val_lt_lem_180, core_arithmetic_eq_zero_lem_530, mul_zero, add_zero]
    exact coeff_eq_zero_of_mvpoly_poly_lem_68 hN hT n (by omega)
  · rw [HahnSeries.C_apply, HahnSeries.single_mul_single, core_arithmetic_eq_zero_lem_530]

theorem deriv_eq_lem_236 {E : Type} [Field E] {μ : Eˣ} {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}
    (hΦ : IsCoeffEqZeroPred6 μ Φ) (y : E⸨X⸩) : LaurentSeries.derivative E (Φ y) =
      Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1)) := by
  have h : defect Φ y = 0 := by
    rw [core_arithmetic_eq_lem_2818 y, val_lt_lem_180, coeff_eq_zero_lem_314 hΦ, core_arithmetic_eq_zero_lem_530]
    simp
  exact sub_eq_zero.mp h

end Field

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.MatrixLinearNs760.CoreArithmeticRingNs
