import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ArtinGaloisNs2622ConvexMeasure34
import Proofs.MatrixLinear.MatrixLinearNs752DetEq342
set_option autoImplicit false

namespace ProjectiveVarieties
open NumberField SmoothHypersurfaces

theorem core_arithmetic_eq_lem_14730 : CoreArithmeticNs14 → IsIdealDiscrFinrankExistsPred → IsDiscrFinrankAbsExistsPred40 := by
  intro o polynomial_rings_eq_lem_2330 N r
  obtain ⟨c₀, h⟩ := polynomial_rings_eq_lem_2330 r
  refine ⟨c₀ ^ N + c₀ * N + c₀ + 2, fun K _ _ hr M D g CoreArithmeticNs646 hg => ?_⟩
  generalize hc : c₀ ^ N + c₀ * N + c₀ + 2 = c
  have d := ArtinGaloisNs2622.convexMeasureDef_34 K
  have q := Nat.zero_le (c₀ ^ N)
  have q' := Nat.zero_le (c₀ * N)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast CoreArithmeticNs646
  obtain ⟨h1, h2⟩ := h K hr (D ^ 2) (Nat.pow_pos CoreArithmeticNs646)
  obtain ⟨γ, t, t0, t1, a, b⟩ := MatrixLinearNs752.ideal_exists_of_prime_lem o.val_fld_6310 g CoreArithmeticNs646 (PolynomialRingsNs56 (c₀ * (D ^ 2 : ℕ) * |(discr K : ℝ)| ^ c₀))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ?_, fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  · rw [mul_pow, ← pow_mul, ← Nat.cast_pow]
    exact ArtinGaloisNs2622.up d (by omega) (by omega)
  · rw [mul_pow, ← mul_assoc, Nat.cast_pow]
    exact mul_le_mul (ArtinGaloisNs2622.up D1 (by omega) (by omega)) (pow_le_pow_right₀ d (by omega)) (by positivity) (by positivity)

end ProjectiveVarieties
