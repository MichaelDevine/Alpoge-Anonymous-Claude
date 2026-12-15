import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.ArtinGaloisNs2622ConvexMeasure34
import Proofs.MatrixLinear.MatrixLinearNs752DetEq342
set_option autoImplicit false

namespace ProjectiveVarieties.E
open NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

theorem core_arithmetic_eq_lem_6548 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IdealDiscrFinrankStruct → IsDiscrFinrankAbsExistsPred8 := by
  rintro o e ⟨c, h⟩
  refine ⟨fun σ => σ + (c + 3), ((e.val_fld_2690 id fun _ => c + 3).2 .id (.const _)).1, fun σ N hN K _ _ M D g CoreArithmeticNs646 hg => ?_⟩
  have d := ArtinGaloisNs2622.convexMeasureDef_34 K
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast CoreArithmeticNs646
  obtain ⟨h1, h2⟩ := h K (D ^ 2) (Nat.pow_pos CoreArithmeticNs646)
  generalize |(discr K : ℝ)| = x at d h1 h2 ⊢
  generalize finrank ℚ K = r at r1 h1 h2 ⊢
  have p : 0 ≤ IsMvpolyPolyCardExistsPred10 c r x := (zero_le_one.trans d).trans (e.val_fld_5762 c 0 r 0 0 x 0 r1 d).1
  have mvpoly_poly_det_exists_lem_2 := one_le_mul_of_one_le_of_one_le D1 d
  obtain ⟨γ, t, t0, t1, a, b⟩ := MatrixLinearNs752.ideal_exists_of_prime_lem o.val_fld_6310 g CoreArithmeticNs646 (PolynomialRingsNs56 ((D ^ 2 : ℕ) * IsMvpolyPolyCardExistsPred10 c r x))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ((e.val_fld_5762 c 0 r 0 N x 0 r1 d).2.2.2.2.1.trans ((e.val_fld_5762 (c + N) (σ + (c + 3)) r r 0 x x r1 d).2.2.1 (by omega) le_rfl le_rfl)),
    fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  have k := e.val_fld_5762 0 0 r 0 2 (D * x) 0 r1 mvpoly_poly_det_exists_lem_2
  have linear_recurrence_eq_lem_486 : (D : ℝ) ^ 2 ≤ IsMvpolyPolyCardExistsPred10 (0 + 2) r (D * x) := (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_right (by positivity) d).trans k.1) 2).trans k.2.2.2.2.1
  have linear_recurrence_eq_lem_500 := (e.val_fld_5762 c c r r 0 x (D * x) r1 d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) D1)
  rw [Nat.cast_pow]
  exact (mul_le_mul linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 p ((sq_nonneg _).trans linear_recurrence_eq_lem_486)).trans ((e.val_fld_5762 (0 + 2) c r 0 0 (D * x) 0 r1 mvpoly_poly_det_exists_lem_2).2.2.2.1.trans
    ((e.val_fld_5762 (0 + 2 + c + 1) (σ + (c + 3)) r r 0 (D * x) (D * x) r1 mvpoly_poly_det_exists_lem_2).2.2.1 (by omega) le_rfl le_rfl))

end ProjectiveVarieties.E
