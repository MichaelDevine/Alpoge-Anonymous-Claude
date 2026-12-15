import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.ArtinGaloisNs2622ConvexMeasure34
set_option autoImplicit false

namespace ProjectiveVarieties.E
open NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ArtinGaloisNs2622

theorem AbelianHeightsNs24.abelian_heights_le_lem_14 {r : ℕ} {d : ℝ} (r1 : 1 ≤ r) (d1 : 1 ≤ d) : (4 * d) ^ r ≤ IsMvpolyPolyCardExistsPred10 2 r d ∧ 4 * d ≤ IsMvpolyPolyCardExistsPred10 2 r d ∧ r * (4 * 2 ^ r * d) ^ r ≤ IsMvpolyPolyCardExistsPred10 2 r d := by
  have core_arithmetic_le_lem_5742 : 2 ≤ 2 * d := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have a : 4 * d ≤ (2 * d) ^ 2 := by nlinarith
  have b : 2 ^ r ≤ (2 * d) ^ r := pow_le_pow_left₀ zero_le_two core_arithmetic_le_lem_5742 r
  have c : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  have e : 4 * 2 ^ r * d ≤ (2 * d) ^ (2 + r) := by
    rw [pow_add, mul_right_comm]
    exact mul_le_mul a b (by positivity) (by positivity)
  refine ⟨(pow_le_pow_left₀ (by positivity) a r).trans ?_, a.trans (pow_le_pow_right₀ x1 (by nlinarith)),
    (mul_le_mul (c.trans b) (pow_le_pow_left₀ (by positivity) e r) (by positivity) (by positivity)).trans ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ x1 (by nlinarith)
  · rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ x1 (by nlinarith)

theorem core_arithmetic_eq_lem_18570 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IdealDiscrFinrankStruct := by
  refine fun _ _ => ⟨2, fun K _ _ D CoreArithmeticNs646 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := AbelianHeightsNs24.abelian_heights_le_lem_14 (finrank_pos (R := ℚ) (M := K)) (convexMeasureDef_34 K)
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I CoreArithmeticNs646 hI
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)))⟩, g⟩
  · obtain ⟨z, h⟩ := tensor_liouville_le_lem_2 K CoreArithmeticNs646 y
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg D))⟩

end ProjectiveVarieties.E
