import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144

private theorem coeff_le_lem_108 (f : ℂ⸨X⸩) (n : ℤ) : (deriv_sum_eq_of_coeff_lem f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  simp [deriv_sum_eq_of_coeff_lem, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

private theorem deriv_eq_lem_352 (F : PowerSeries ℂ) :
    deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ F) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) F) := by
  ext n
  rw [coeff_le_lem_108, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · simp only [h, ↓reduceIte]
    by_cases h1 : n + 1 < 0
    · simp only [h1, ↓reduceIte, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, Int.natAbs_natCast, mul_comm]
    push_cast; ring

private theorem convex_measure_eq_lem_5536 (m : ℤ) (h : ℂ⸨X⸩) :
    deriv_sum_eq_of_coeff_lem (HahnSeries.single m 1 * h) =
      algebraMap ℂ ℂ⸨X⸩ (m : ℂ) * (HahnSeries.single (m - 1) 1 * h) +
        HahnSeries.single m 1 * deriv_sum_eq_of_coeff_lem h := by
  ext n
  simp only [HahnSeries.coeff_add, coeff_le_lem_108, HahnSeries.coeff_single_mul,
    LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    one_mul]
  rw [show n + 1 - m = n - (m - 1) by ring, show n - m + 1 = n - (m - 1) by ring]
  push_cast; ring

private theorem core_arithmetic_eq_lem_13228 (m n : ℤ) :
    (HahnSeries.single (m + n) (1 : ℂ) : ℂ⸨X⸩) = HahnSeries.single m 1 * HahnSeries.single n 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

theorem matrix_linear_eq_lem_5100 (f g : ℂ⸨X⸩) : deriv_sum_eq_of_coeff_lem (f * g) = deriv_sum_eq_of_coeff_lem f * g + f * deriv_sum_eq_of_coeff_lem g := by
  obtain ⟨a, P, rfl⟩ : ∃ a P, f = HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩
  obtain ⟨b, Q, rfl⟩ : ∃ b Q, g = HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart g).symm⟩
  have hPQ : deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ P) * HahnSeries.ofPowerSeries ℤ ℂ Q +
        HahnSeries.ofPowerSeries ℤ ℂ P * deriv_sum_eq_of_coeff_lem (HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [← map_mul, deriv_eq_lem_352, deriv_eq_lem_352, deriv_eq_lem_352, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have e : HahnSeries.single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      HahnSeries.single (a + b) 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [core_arithmetic_eq_lem_13228]; ring
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
  rw [e, convex_measure_eq_lem_5536, convex_measure_eq_lem_5536, convex_measure_eq_lem_5536, hPQ]
  have h1 : (HahnSeries.single (a + 1 + (b + 1)) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 *
        HahnSeries.single 1 1 := by
    simp only [← core_arithmetic_eq_lem_13228]; ring_nf
  have h2 : (HahnSeries.single (a + 1 + (b + 1) - 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 := by
    simp only [← core_arithmetic_eq_lem_13228]; ring_nf
  have h3 : (HahnSeries.single (a + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single 1 1 :=
    core_arithmetic_eq_lem_13228 a 1
  have h4 : (HahnSeries.single (b + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single b 1 * HahnSeries.single 1 1 :=
    core_arithmetic_eq_lem_13228 b 1
  rw [h1, h2, add_sub_cancel_right, add_sub_cancel_right, h3, h4]
  simp only [Int.cast_add, Int.cast_one, map_add, map_one]
  ring_nf

private theorem coeff_eq_zero_lem_204 (c : ℂ) : deriv_sum_eq_of_coeff_lem (algebraMap ℂ ℂ⸨X⸩ c) = 0 := by
  ext n
  rw [coeff_le_lem_108, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

def matrixLinearDef_750 : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := deriv_sum_eq_of_coeff_lem
  map_add' f g := map_add _ f g
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, matrix_linear_eq_lem_5100, coeff_eq_zero_lem_204, zero_mul, zero_add,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  map_one_eq_zero' := by
    ext n
    change (deriv_sum_eq_of_coeff_lem 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [← map_one (algebraMap ℂ ℂ⸨X⸩), coeff_eq_zero_lem_204]
  leibniz' f g := by
    change deriv_sum_eq_of_coeff_lem (f * g) = f • deriv_sum_eq_of_coeff_lem g + g • deriv_sum_eq_of_coeff_lem f
    rw [matrix_linear_eq_lem_5100, smul_eq_mul, smul_eq_mul]; ring

theorem matrix_linear_eq_lem_3016 (f : ℂ⸨X⸩) : matrixLinearDef_750 f = deriv_sum_eq_of_coeff_lem f := rfl

theorem deriv_eq_lem_508 (P : ℂ[X]) (y : ℂ⸨X⸩) : deriv_sum_eq_of_coeff_lem (aeval y P) = aeval y (derivative P) * deriv_sum_eq_of_coeff_lem y := by
  rw [← matrix_linear_eq_lem_3016, Derivation.map_aeval, smul_eq_mul, matrix_linear_eq_lem_3016]

theorem polynomial_rings_iff_lem_322 {f : ℂ⸨X⸩} (hf : f ≠ 0) (ho : f.order ≠ 0) : deriv_sum_eq_of_coeff_lem f ≠ 0 := by
  intro h
  have := congrArg (fun g : ℂ⸨X⸩ => g.coeff (f.order - 1)) h
  simp only [coeff_le_lem_108, sub_add_cancel, HahnSeries.coeff_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ho (by exact_mod_cast h1)
  · exact hf (HahnSeries.coeff_order_eq_zero.mp h1)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {φ : ℂ⸨X⸩} (hφ : φ.order < 0) {p : ℂ[X]} (hp : p ≠ 0) : aeval φ p ≠ 0 := by
  induction h : p.natDegree generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h, aeval_C]
    intro h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero h, C_eq_zero]
    exact (algebraMap ℂ ℂ⸨X⸩).injective (h0.trans (map_zero _).symm)
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, h]; exact_mod_cast Nat.succ_ne_zero n)
    have hq := mul_divByMonic_eq_iff_isRoot.mpr hr
    have polynomial_rings_eq_lem_1442 : p /ₘ (X - C r) ≠ 0 := by
      intro polynomial_rings_eq_lem_1442; rw [polynomial_rings_eq_lem_1442, mul_zero] at hq; exact hp hq.symm
    have IsPolyCoeffNatDegLePred6 : (p /ₘ (X - C r)).natDegree = n := by
      have := natDegree_mul (X_sub_C_ne_zero r) polynomial_rings_eq_lem_1442
      rw [hq, h, natDegree_X_sub_C] at this; omega
    rw [← hq, map_mul]
    refine mul_ne_zero ?_ (ih polynomial_rings_eq_lem_1442 IsPolyCoeffNatDegLePred6)
    rw [map_sub, aeval_X, aeval_C, sub_ne_zero]
    intro he
    rw [he, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144
