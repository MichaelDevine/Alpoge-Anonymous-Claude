import Proofs.SchemesCurves.ArtinGaloisNs780SchemesCurvesLt

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {B : Type} [CommRing B]
theorem core_arithmetic_exists_lem_760 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem core_arithmetic_exists_lem_54 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem core_arithmetic_exists_lem_370 (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem core_arithmetic_exists_lem_1130 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem core_arithmetic_exists_lem_956 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t

structure MatrixLinearNs1586 (C : CoreArithmeticNs104 K t) (μ φ a δ : A) : Prop where
  val_fld_852 : ArtinGaloisNs2926 μ
  val_fld_1126 : ArtinGaloisNs2926 φ
  ga : SchemesCurvesNs400 1 a
  val_fld_3610 : SchemesCurvesNs400 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = T + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : CoreArithmeticNs104 K t} {μ φ a δ : coreArithmeticDef_1030 K t}
theorem CoreArithmeticNs104.core_arithmetic_exists_lem_700 (C : CoreArithmeticNs104 K t) {u d : A} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + T) + d * (T + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_760 μ u a d T h
  obtain ⟨r', hr'⟩ := core_arithmetic_exists_lem_54 μ u a d T h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.schemes_curves_ne_zero_lem_44 (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + T) + d * (T + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem CoreArithmeticNs104.val_iff_lem_8 [IsAlgClosed K] (C : CoreArithmeticNs104 K t) (val_fld_852 : ArtinGaloisNs2926 μ) (h : polynomial_rings_eq_lem_2 (2 : A) ≤ polynomial_rings_eq_lem_2 (μ ^ 4)) (hz : polynomial_rings_eq_lem_2 (C.z - 1) ≤ polynomial_rings_eq_lem_2 μ)
    (hx : polynomial_rings_eq_lem_2 (C.x - T) ≤ polynomial_rings_eq_lem_2 μ) : ∃ φ a δ, MatrixLinearNs1586 C μ φ a δ := by
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  obtain ⟨u, hu, matrix_linear_eq_lem_2250, -⟩ := (val_fld_852.pow 4).discr_finrank_dvd_lem h
  obtain ⟨φ, val_fld_1126, rfl⟩ := (matrix_linear_eq_lem_2250 (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2)).matrix_linear_exists_of_poly_lem (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := val_fld_852.discr_finrank_dvd_lem hz
  obtain ⟨d, hd, -, tac_step_4⟩ := val_fld_852.discr_finrank_dvd_lem (schemes_curves_le_lem_358 hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = T + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.core_arithmetic_exists_lem_700 hu e1 e2
  obtain ⟨δ, rfl, -, val_fld_3610⟩ := val_fld_1126.discr_finrank_dvd_lem (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (sum_exists_lem_68 _) (by
    rw [← abs_le_lem_1528, ← abs_le_lem_1528, hr]; exact schemes_curves_le_lem_272 _ _))
  exact ⟨φ, a, δ, val_fld_852, val_fld_1126, ga 1 (by gg), val_fld_3610 1 (tac_step_4 1 (by gg)), e1, e2, hu⟩
namespace MatrixLinearNs1586
variable (N : MatrixLinearNs1586 C μ φ a δ)
include N
theorem core_arithmetic_ne_zero_lem_264 : μ ≠ 0 := by rintro rfl; exact C.schemes_curves_ne_zero_lem_44 (by simpa using N.two)
theorem schemesCurvesDef_408 : φ ≠ 0 := by rintro rfl; exact C.schemes_curves_ne_zero_lem_44 (by simpa using N.two)
theorem convexMeasureDef_116 : ∃ r, (δ ^ 2 - (a * (1 + T) + φ * δ * (T + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.core_arithmetic_exists_lem_700 N.two N.hz N.hx
  generalize a * (1 + T) + φ * δ * (T + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.schemesCurvesDef_408) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : A} (h : polynomial_rings_eq_lem_2 f < polynomial_rings_eq_lem_2 g) : polynomial_rings_eq_lem_2 (μ ^ n * f) < polynomial_rings_eq_lem_2 (μ ^ n * g) := by
  rw [(N.val_fld_852.pow n).abs_le_lem_2278, (N.val_fld_852.pow n).abs_le_lem_2278]
  exact mul_lt_mul_of_pos_left h (schemes_curves_ne_zero_lem_188 (pow_ne_zero n N.core_arithmetic_ne_zero_lem_264))
theorem abs_prod_le_lem (L : List (ℕ × A)) {π s y₀ y₁ : A} (hL : L.Forall fun q => SchemesCurvesNs400 q.1 q.2) (val_fld_2010 : ArtinGaloisNs2926 π)
    (h1 : polynomial_rings_eq_lem_2 (φ ^ 8 * μ ^ 2) < polynomial_rings_eq_lem_2 π) (g₀ : SchemesCurvesNs400 3 y₀) (g₁ : SchemesCurvesNs400 3 y₁)
    (h : polynomial_rings_eq_lem_2 ((a * (1 + T) + φ * δ * (T + μ * a)) ^ 4 * C.p - π * s - T ^ 7 * y₀ - y₁) < polynomial_rings_eq_lem_2 π) :
    ∃ R : PolynomialRingsNs6 K t, R.ConvexMeasureNs74 L ∧ ∃ y y', R.CoreArithmeticNs3170 3 y ∧ R.CoreArithmeticNs3170 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have val_fld_852 := N.val_fld_852
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_760 μ _ a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.coreArithmeticDef_804 L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by cn) ((congrArg polynomial_rings_eq_lem_2 N.two).le.trans (schemes_curves_le_lem_272 _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact schemes_curves_le_lem_272 _ _) (by rw [N.hx, add_sub_cancel_left]; exact schemes_curves_le_lem_272 _ _)
    ((congrArg polynomial_rings_eq_lem_2 e).trans_lt (N.up 4 h1)) (by gg) (by gg) ?_
  exact (congrArg polynomial_rings_eq_lem_2 (by rw [matrixLinearDef_936, hr, e]; ring)).trans_lt (N.up 4 (schemes_curves_le_lem_88 h ((schemes_curves_le_lem_272 _ (r * C.p)).trans_lt h1)))
theorem logFinPlaceDef {π s y y' : A} (val_fld_2010 : ArtinGaloisNs2926 π) (h1 : polynomial_rings_eq_lem_2 (φ ^ 16 * μ ^ 2) < polynomial_rings_eq_lem_2 π) (hy : SchemesCurvesNs400 3 y) (hy' : SchemesCurvesNs400 3 y')
    (h : polynomial_rings_eq_lem_2 ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - T ^ 7 * y - y') < polynomial_rings_eq_lem_2 π) :
    ∃ u u', SchemesCurvesNs400 3 u ∧ SchemesCurvesNs400 3 u' ∧ ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have val_fld_852 := N.val_fld_852
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_370 μ _ a N.two
  rw [← N.hz] at hr
  refine C.logFinPlaceDef (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by cn) (by gg) (by gg) ?_
  exact (congrArg polynomial_rings_eq_lem_2 (by rw [hr]; ring)).trans_lt (N.up 8 (schemes_curves_le_lem_88 h ((schemes_curves_le_lem_272 _ (r * C.p)).trans_lt h1)))
end MatrixLinearNs1586

end Arithmetic2.ArtinGaloisNs780
