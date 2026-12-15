import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.CoreArithmetic.MatrixLinearNs2644NormIntegralEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.MatrixLinearNs2644
open Polynomial

theorem poly_coeff_nat_deg_ne_zero_lem {K : Type} [Field K] {R : ℕ} {z : K} (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R z⁻¹ := let ⟨_, a, b, c, e⟩ := h; core_arithmetic_eq_lem_90 a c b e
theorem coeff_ne_zero_lem_18 {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {R : ℕ} {z : K} (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R (f z) :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (aeval_algHom_apply f.toIntAlgHom z P).trans ((congrArg f u.2.2.2).trans f.map_zero)⟩
theorem polynomial_rings_eq_of_coeff_lem_18 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {R : ℕ} {z : K} (h : PolynomialRingsNs410 R (f z)) : PolynomialRingsNs410 R z :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (map_eq_zero f).1 ((aeval_algHom_apply f.toIntAlgHom z P).symm.trans u.2.2.2)⟩
theorem norm_le_lem_130 : IsNormAbsNeZeroPred := fun R z h => by
  have n : ∀ w : ℂ, PolynomialRingsNs410 R w → ‖w‖ ≤ R + 1 := fun w ⟨_, a, _, c, e⟩ => norm_integral_eq_of_measurable_lem a c e
  have d : ∀ q : ℚ, PolynomialRingsNs410 R q → q.den ≤ R := fun q ⟨_, a, _, c, e⟩ => den a c e
  have i : IsIntegral ℤ (R.factorial * z) := let ⟨_, a, _, c, e⟩ := h; int a c e
  refine ⟨n z h, fun z0 => ?_, poly_coeff_nat_deg_ne_zero_lem h, fun σ => coeff_ne_zero_lem_18 σ.toRingHom h, i,
    fun p hp l V v => convex_measure_mem_lem_12 v ((hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 l.not_ge)).symm) i, ?_⟩
  · have := n _ (poly_coeff_nat_deg_ne_zero_lem h)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z0)] at this
  rintro q rfl
  have k : PolynomialRingsNs410 R q := polynomial_rings_eq_of_coeff_lem_18 (Rat.castHom ℂ) h
  refine ⟨d q k, ?_⟩
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  have := d _ (poly_coeff_nat_deg_ne_zero_lem k)
  rw [Rat.den_inv_of_ne_zero q0] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

end PureShimuraBounds.K.MatrixLinearNs2644
