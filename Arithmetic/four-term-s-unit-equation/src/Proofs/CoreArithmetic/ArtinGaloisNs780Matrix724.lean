import Proofs.SchemesCurves.ArtinGaloisNs780SchemesCurvesLt

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

def matrixDef_724 {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem core_arithmetic_eq_lem_14002 {B : Type} [CommRing B] (x t z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : matrix_linear_mem_lem_1776 ^ 8 = -1)
    (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1) (ha : al ^ 4 = 2) :
    matrixDef_724 al (x ^ 2 + (matrix_linear_mem_lem_1776 * t) ^ 2 - al * (z * matrix_linear_ne_zero_lem_38)) (z * matrix_linear_ne_zero_lem_38) (x * (matrix_linear_mem_lem_1776 * t)) =
      matrixDef_724 al (z ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (x * (matrix_linear_mem_lem_1776 * t))) (x * (matrix_linear_mem_lem_1776 * t)) (z * matrix_linear_ne_zero_lem_38) := by
  unfold matrixDef_724
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * matrix_linear_ne_zero_lem_38) ^ 4 - (x * (matrix_linear_mem_lem_1776 * t)) ^ 4) * ha

theorem core_arithmetic_prop_lem_2350 {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 al : F) (h1 : matrix_linear_mem_lem_1776 ^ 8 = -1)
    (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1) (ha : al ^ 4 = 2) (witt_subspace_eq_lem_336 : a 0 ^ 2 + (matrix_linear_mem_lem_1776 * a 1) ^ 2 - al * (a 2 * matrix_linear_ne_zero_lem_38) = 0)
    (core_arithmetic_exists_lem_182 : a 2 ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (a 0 * (matrix_linear_mem_lem_1776 * a 1)) = 0) : IsPolynomialRingsEqPred1046 (sum_eq_lem_2612 a) := by
  refine ⟨1, al, a 0, matrix_linear_mem_lem_1776 * a 1, a 2, matrix_linear_ne_zero_lem_38, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sum_eq_lem_2612]
  · simp [sum_eq_lem_2612, mul_pow, h1]
  · simp [sum_eq_lem_2612]
  · simp [sum_eq_lem_2612, h2, h3]
  · linear_combination witt_subspace_eq_lem_336
  · linear_combination core_arithmetic_exists_lem_182

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t

theorem core_arithmetic_eq_lem_5188 {z : A} (hz : z ^ 8 = -1) : polynomial_rings_eq_lem_2 z = 1 := by
  have := congrArg polynomial_rings_eq_lem_2 hz
  rw [abs_le_lem_1528, schemes_curves_eq_lem_2264, schemes_curves_eq_zero_lem_50] at this
  exact (pow_eq_one_iff_of_nonneg (sum_exists_lem_68 z) (by norm_num)).1 this

theorem core_arithmetic_lt_lem_514 (C : CoreArithmeticNs104 K t) {al : A} (ha : al ^ 4 = 2) : polynomial_rings_eq_lem_2 al ^ 4 = 1 / 2 ∧ 0 < polynomial_rings_eq_lem_2 al ∧ 1 / 2 < polynomial_rings_eq_lem_2 al ^ 2 := by
  have witt_subspace_eq_lem_3180 : polynomial_rings_eq_lem_2 al ^ 4 = 1 / 2 := by rw [← abs_le_lem_1528, ha, C.polynomial_rings_not_lem_24]
  have s0 : 0 < polynomial_rings_eq_lem_2 al := by
    rcases (sum_exists_lem_68 al).lt_or_eq with h | h
    · exact h
    · rw [← h] at witt_subspace_eq_lem_3180; norm_num at witt_subspace_eq_lem_3180
  have s1 := schemes_curves_le_lem_120 al
  refine ⟨witt_subspace_eq_lem_3180, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (polynomial_rings_eq_lem_2 al), mul_nonneg (sq_nonneg (polynomial_rings_eq_lem_2 al)) (sub_nonneg.2 h)]

theorem core_arithmetic_eq_lem_22386 (C : CoreArithmeticNs104 K t) (hx : polynomial_rings_eq_lem_2 (C.x - T) < 1) (hz : polynomial_rings_eq_lem_2 (C.z - 1) < 1) (R : PolynomialRingsNs6 K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_636 (C : CoreArithmeticNs104 K t) {matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 al CoreArithmeticNs1878 IsValProdExistsPred : A} (c1 : ArtinGaloisNs2926 matrix_linear_mem_lem_1776) (c2 : ArtinGaloisNs2926 matrix_linear_ne_zero_lem_38) (matrix_deriv_coeff_eq_lem : ArtinGaloisNs2926 al)
    (h1 : matrix_linear_mem_lem_1776 ^ 8 = -1) (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : polynomial_rings_eq_lem_2 (C.x - T) < 1) (hz : polynomial_rings_eq_lem_2 (C.z - 1) < 1)
    (e1 : CoreArithmeticNs1878 = C.x ^ 2 + (matrix_linear_mem_lem_1776 * T) ^ 2 - al * (C.z * matrix_linear_ne_zero_lem_38)) (e2 : IsValProdExistsPred = C.z ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (C.x * (matrix_linear_mem_lem_1776 * T)))
    (mvpoly_poly_eq_lem_1986 : polynomial_rings_eq_lem_2 CoreArithmeticNs1878 < polynomial_rings_eq_lem_2 (2 * al)) (polynomial_rings_eq_lem_4406 : polynomial_rings_eq_lem_2 IsValProdExistsPred < polynomial_rings_eq_lem_2 (2 * al)) : CoreArithmeticNs1878 = 0 ∧ IsValProdExistsPred = 0 := by
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  have g1 : SchemesCurvesNs400 2 CoreArithmeticNs1878 := by rw [e1]; gg
  have g2 : SchemesCurvesNs400 2 IsValProdExistsPred := by rw [e2]; gg
  have e := core_arithmetic_eq_lem_14002 C.x T C.z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨witt_subspace_eq_lem_3180, s0, det_eq_lem_132⟩ := core_arithmetic_lt_lem_514 C ha
  have val_fld_1828 : polynomial_rings_eq_lem_2 (2 * al) = polynomial_rings_eq_lem_2 al / 2 := by rw [(ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).abs_le_lem_2278, C.polynomial_rings_not_lem_24]; ring
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨π, val_fld_2010, hπ⟩ := abs_le_lem_806 CoreArithmeticNs1878 IsValProdExistsPred
  have hp : 0 < polynomial_rings_eq_lem_2 π := by
    rw [hπ]
    by_cases witt_subspace_eq_lem_336 : CoreArithmeticNs1878 = 0
    · exact (schemes_curves_ne_zero_lem_188 fun core_arithmetic_exists_lem_182 => coeff_ne_zero_of_val_lem ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩).trans_le (le_max_right _ _)
    · exact (schemes_curves_ne_zero_lem_188 witt_subspace_eq_lem_336).trans_le (le_max_left _ _)
  have h_eq_hyp_8246 : π ≠ 0 := artin_galois_ne_zero_lem_640 hp
  have hm : polynomial_rings_eq_lem_2 π < polynomial_rings_eq_lem_2 al / 2 := by rw [hπ, ← val_fld_1828]; exact max_lt mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨witt_subspace_eq_lem_336, matrix_linear_le_lem_506, -, h_step_hyp_32614⟩ := val_fld_2010.discr_finrank_dvd_lem ((le_max_left _ _).trans_eq hπ.symm : polynomial_rings_eq_lem_2 CoreArithmeticNs1878 ≤ polynomial_rings_eq_lem_2 π)
  obtain ⟨core_arithmetic_exists_lem_182, matrixLinearDef_1088, -, h_eq_hyp_3252⟩ := val_fld_2010.discr_finrank_dvd_lem ((le_max_right _ _).trans_eq hπ.symm : polynomial_rings_eq_lem_2 IsValProdExistsPred ≤ polynomial_rings_eq_lem_2 π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * matrix_linear_ne_zero_lem_38) ^ 3 * witt_subspace_eq_lem_336 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 3 * core_arithmetic_exists_lem_182) =
      -((2 ^ 3 * al * π) * ((C.x * (matrix_linear_mem_lem_1776 * T)) * (C.z * matrix_linear_ne_zero_lem_38) ^ 2 * core_arithmetic_exists_lem_182 - (C.z * matrix_linear_ne_zero_lem_38) * (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * witt_subspace_eq_lem_336) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * witt_subspace_eq_lem_336 ^ 2 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * core_arithmetic_exists_lem_182 ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * core_arithmetic_exists_lem_182 ^ 2 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * witt_subspace_eq_lem_336 ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * matrix_linear_ne_zero_lem_38) * witt_subspace_eq_lem_336 ^ 3 - (C.x * (matrix_linear_mem_lem_1776 * T)) * core_arithmetic_exists_lem_182 ^ 3) +
        π ^ 4 * (witt_subspace_eq_lem_336 ^ 4 - core_arithmetic_exists_lem_182 ^ 4)) := by
    rw [matrix_linear_le_lem_506, matrixLinearDef_1088] at e
    unfold matrixDef_724 at e
    linear_combination e
  have h_eq_hyp_1426 : ArtinGaloisNs2926 (2 ^ 2 * al ^ 3 * π) := (((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).mul (matrix_deriv_coeff_eq_lem.pow 3)).mul val_fld_2010
  have combinatoricsGraphDef_634 : polynomial_rings_eq_lem_2 (2 ^ 2 * al ^ 3 * π) = polynomial_rings_eq_lem_2 al ^ 3 * polynomial_rings_eq_lem_2 π / 4 := by
    rw [(((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).mul (matrix_deriv_coeff_eq_lem.pow 3)).abs_le_lem_2278, ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]; ring
  have t1 : ∀ g, polynomial_rings_eq_lem_2 ((2 ^ 3 * al * π) * g) < polynomial_rings_eq_lem_2 al ^ 3 * polynomial_rings_eq_lem_2 π / 4 := fun g => by
    refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
    rw [(((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 3).mul matrix_deriv_coeff_eq_lem).abs_le_lem_2278, ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 3).abs_le_lem_2278, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 det_eq_lem_132)]
  have t2 : ∀ g, polynomial_rings_eq_lem_2 ((2 * al ^ 2 * π ^ 2) * g) < polynomial_rings_eq_lem_2 al ^ 3 * polynomial_rings_eq_lem_2 π / 4 := fun g => by
    refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
    rw [((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).mul (matrix_deriv_coeff_eq_lem.pow 2)).abs_le_lem_2278, (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < polynomial_rings_eq_lem_2 al - 2 * polynomial_rings_eq_lem_2 π)]
  have matrix_linear_le_lem_2088 : ∀ g, polynomial_rings_eq_lem_2 ((2 ^ 2 * π ^ 2) * g) < polynomial_rings_eq_lem_2 al ^ 3 * polynomial_rings_eq_lem_2 π / 4 := fun g => by
    refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
    rw [((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
    have : polynomial_rings_eq_lem_2 π < polynomial_rings_eq_lem_2 al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 det_eq_lem_132)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have matrix_linear_lt_lem_352 : ∀ g, polynomial_rings_eq_lem_2 ((2 ^ 2 * al * π ^ 3) * g) < polynomial_rings_eq_lem_2 al ^ 3 * polynomial_rings_eq_lem_2 π / 4 := fun g => by
    refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
    rw [(((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).mul matrix_deriv_coeff_eq_lem).abs_le_lem_2278, ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < polynomial_rings_eq_lem_2 al - polynomial_rings_eq_lem_2 π)
      (by linarith : (0 : ℝ) < polynomial_rings_eq_lem_2 al + polynomial_rings_eq_lem_2 π))]
  have matrix_linear_eq_lem_12402 : ∀ g, polynomial_rings_eq_lem_2 (π ^ 4 * g) < polynomial_rings_eq_lem_2 al ^ 3 * polynomial_rings_eq_lem_2 π / 4 := fun g => by
    refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
    rw [abs_le_lem_1528]
    have hd : (0 : ℝ) < polynomial_rings_eq_lem_2 al / 2 - polynomial_rings_eq_lem_2 π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : polynomial_rings_eq_lem_2 ((C.z * matrix_linear_ne_zero_lem_38) ^ 3 * witt_subspace_eq_lem_336 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 3 * core_arithmetic_exists_lem_182) < 1 := by
    refine h_eq_hyp_1426.schemes_curves_lt_lem_130 ?_
    rw [key, schemes_curves_eq_lem_2264, combinatoricsGraphDef_634]
    exact schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (t1 _) (t2 _)) (matrix_linear_le_lem_2088 _)) (matrix_linear_lt_lem_352 _)) (matrix_linear_eq_lem_12402 _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, witt_subspace_eq_lem_336), (2, core_arithmetic_exists_lem_182)] ⟨h_step_hyp_32614 2 g1, h_eq_hyp_3252 2 g2⟩
  have matrixMatrixDef_106 : ∀ v, R.ρ v witt_subspace_eq_lem_336 = 0 ∧ R.ρ v core_arithmetic_exists_lem_182 = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, complexAnalyticDef_58⟩ := core_arithmetic_eq_lem_22386 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, complexAnalyticDef_58, one_mul] at e0
    have n1 : R.ρ v matrix_linear_mem_lem_1776 ≠ 0 := R.nz c1 (core_arithmetic_eq_lem_5188 h1) v
    have polynomial_rings_not_lem_24 : R.ρ v matrix_linear_ne_zero_lem_38 ≠ 0 := R.nz c2 (core_arithmetic_eq_lem_5188 h2) v
    have linear_recurrence_eq_lem_476 := PolynomialRingsNs712.mvpoly_poly_eq_lem_20 (y := R.ρ v matrix_linear_ne_zero_lem_38 ^ 3 * R.ρ v witt_subspace_eq_lem_336) (x := R.ρ v matrix_linear_mem_lem_1776 ^ 3 * R.ρ v core_arithmetic_exists_lem_182) (R.core_arithmetic_mem_lem_348 v) (PolynomialRingsNs712.core_arithmetic_eq_lem_3956 6)
      ((PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (pow_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) c1 v) 3)).mul (r2.1 v))
      ((PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (pow_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have linear_recurrence_eq_lem_500 : R.ρ v core_arithmetic_exists_lem_182 = 0 := (mul_eq_zero.1 linear_recurrence_eq_lem_476).resolve_left (pow_ne_zero 3 n1)
    rw [linear_recurrence_eq_lem_500, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 polynomial_rings_not_lem_24), linear_recurrence_eq_lem_500⟩
  have l1 : polynomial_rings_eq_lem_2 CoreArithmeticNs1878 < polynomial_rings_eq_lem_2 π := by rw [matrix_linear_le_lem_506]; exact val_fld_2010.core_arithmetic_le_lem_36 h_eq_hyp_8246 ((R.ker witt_subspace_eq_lem_336).2 fun v => (matrixMatrixDef_106 v).1)
  have sqrtNormIntegralDef : polynomial_rings_eq_lem_2 IsValProdExistsPred < polynomial_rings_eq_lem_2 π := by rw [matrixLinearDef_1088]; exact val_fld_2010.core_arithmetic_le_lem_36 h_eq_hyp_8246 ((R.ker core_arithmetic_exists_lem_182).2 fun v => (matrixMatrixDef_106 v).2)
  have := max_lt l1 sqrtNormIntegralDef
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem core_arithmetic_eq_lem_4300 (C : CoreArithmeticNs104 K t) {matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 : A} (c1 : ArtinGaloisNs2926 matrix_linear_mem_lem_1776) (c2 : ArtinGaloisNs2926 matrix_linear_ne_zero_lem_38) (h1 : matrix_linear_mem_lem_1776 ^ 8 = -1) (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1)
    (hx : polynomial_rings_eq_lem_2 (C.x - T) < 1) (hz : polynomial_rings_eq_lem_2 (C.z - 1) < 1) :
    polynomial_rings_eq_lem_2 (C.z * matrix_linear_ne_zero_lem_38) = 1 ∧ polynomial_rings_eq_lem_2 (C.x * (matrix_linear_mem_lem_1776 * T)) = 1 := by
  constructor
  · have := C.core_arithmetic_prop_of_tendsto_lem_2 (u := C.z * matrix_linear_ne_zero_lem_38) (g := 1) fun R v => by
      rw [map_mul, (core_arithmetic_eq_lem_22386 C hx hz R v).2, one_mul]; exact R.nz c2 (core_arithmetic_eq_lem_5188 h2) v
    simpa [schemes_curves_eq_zero_lem_50] using this
  · have := C.core_arithmetic_prop_of_tendsto_lem_2 (u := C.x * (matrix_linear_mem_lem_1776 * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (core_arithmetic_eq_lem_22386 C hx hz R v).1]
      exact mul_ne_zero (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v)) (mul_ne_zero (R.nz c1 (core_arithmetic_eq_lem_5188 h1) v) (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v)))
    simpa [schemes_curves_eq_zero_lem_50] using this

theorem core_arithmetic_exists_lem_196 {π Q e w : A} (val_fld_2010 : ArtinGaloisNs2926 π) (ce : ArtinGaloisNs2926 e) (hw : polynomial_rings_eq_lem_2 w = 1) (hQ : polynomial_rings_eq_lem_2 Q ≤ polynomial_rings_eq_lem_2 π)
    (h : polynomial_rings_eq_lem_2 (Q - e * w) < polynomial_rings_eq_lem_2 π) : ∃ q f, Q = π * q ∧ e = π * f ∧ ArtinGaloisNs2926 f ∧ polynomial_rings_eq_lem_2 (q - f * w) < 1 := by
  have he : polynomial_rings_eq_lem_2 e ≤ polynomial_rings_eq_lem_2 π := by
    have : polynomial_rings_eq_lem_2 (e * w) ≤ polynomial_rings_eq_lem_2 π := by
      have := schemes_curves_le_lem_358 hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.abs_le_lem_2278, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := val_fld_2010.discr_finrank_dvd_lem he
  obtain ⟨q, rfl, -, -⟩ := val_fld_2010.discr_finrank_dvd_lem hQ
  refine ⟨q, f, rfl, rfl, cf ce, val_fld_2010.schemes_curves_lt_lem_130 ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem core_arithmetic_lt_lem_430 {s m : ℝ} (s0 : 0 < s) (det_eq_lem_132 : 1 / 2 < s ^ 2) (witt_subspace_eq_lem_3180 : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 det_eq_lem_132)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have h_le_hyp_4158 : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem matrix_linear_prop_lem_442 (C : CoreArithmeticNs104 K t) {matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 al e1 e2 : A} (c1 : ArtinGaloisNs2926 matrix_linear_mem_lem_1776) (c2 : ArtinGaloisNs2926 matrix_linear_ne_zero_lem_38) (matrix_deriv_coeff_eq_lem : ArtinGaloisNs2926 al) (h_step_hyp_12234 : ArtinGaloisNs2926 e1)
    (h_step_hyp_47088 : ArtinGaloisNs2926 e2) (h1 : matrix_linear_mem_lem_1776 ^ 8 = -1) (h2 : matrix_linear_ne_zero_lem_38 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : polynomial_rings_eq_lem_2 (C.x - T) < 1)
    (hz : polynomial_rings_eq_lem_2 (C.z - 1) < 1) (mvpoly_poly_eq_lem_1986 : polynomial_rings_eq_lem_2 (al * e1) < polynomial_rings_eq_lem_2 (2 : A)) (polynomial_rings_eq_lem_4406 : polynomial_rings_eq_lem_2 (al * e2) < polynomial_rings_eq_lem_2 (2 : A))
    (r1 : polynomial_rings_eq_lem_2 (C.x ^ 2 + (matrix_linear_mem_lem_1776 * T) ^ 2 - al * (C.z * matrix_linear_ne_zero_lem_38) - e1 * (C.z * matrix_linear_ne_zero_lem_38)) < polynomial_rings_eq_lem_2 (2 * al))
    (r2 : polynomial_rings_eq_lem_2 (C.z ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (C.x * (matrix_linear_mem_lem_1776 * T)) - e2 * (C.x * (matrix_linear_mem_lem_1776 * T))) < polynomial_rings_eq_lem_2 (2 * al)) :
    ∃ abelianHeightsDef_260 complexAnalyticDef_38 : A, ArtinGaloisNs2926 abelianHeightsDef_260 ∧ ArtinGaloisNs2926 complexAnalyticDef_38 ∧ abelianHeightsDef_260 ^ 8 = -1 ∧ complexAnalyticDef_38 ^ 8 = -1 ∧ C.x ^ 2 + (abelianHeightsDef_260 * T) ^ 2 - al * (C.z * complexAnalyticDef_38) = 0 ∧
      C.z ^ 2 + complexAnalyticDef_38 ^ 2 - al * (C.x * (abelianHeightsDef_260 * T)) = 0 := by
  have convexMeasureDef_464 := C.convexMeasureDef_464
  have submoduleZmodDef_2 := C.submoduleZmodDef_2
  obtain ⟨witt_subspace_eq_lem_3180, s0, det_eq_lem_132⟩ := core_arithmetic_lt_lem_514 C ha
  have val_fld_1828 : polynomial_rings_eq_lem_2 (2 * al) = polynomial_rings_eq_lem_2 al / 2 := by rw [(ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).abs_le_lem_2278, C.polynomial_rings_not_lem_24]; ring
  have h_step_hyp_6180 : ArtinGaloisNs2926 (2 * al) := (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).mul matrix_deriv_coeff_eq_lem
  have s1 : polynomial_rings_eq_lem_2 al < 1 := by nlinarith [schemes_curves_le_lem_120 al]
  obtain ⟨h_norm_hyp_138, wittSubspaceDef_592⟩ := core_arithmetic_eq_lem_4300 C c1 c2 h1 h2 hx hz
  set CoreArithmeticNs1878 := C.x ^ 2 + (matrix_linear_mem_lem_1776 * T) ^ 2 - al * (C.z * matrix_linear_ne_zero_lem_38) with h_step_hyp_51594
  set IsValProdExistsPred := C.z ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (C.x * (matrix_linear_mem_lem_1776 * T)) with h_step_hyp_17390
  have g1 : SchemesCurvesNs400 2 CoreArithmeticNs1878 := by rw [h_step_hyp_51594]; gg
  have g2 : SchemesCurvesNs400 2 IsValProdExistsPred := by rw [h_step_hyp_17390]; gg
  have e := core_arithmetic_eq_lem_14002 C.x T C.z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 al C.eq h1 h2 ha
  rw [← h_step_hyp_51594, ← h_step_hyp_17390] at e
  have h_eq_hyp_2674 : polynomial_rings_eq_lem_2 e1 < 1 / (2 * polynomial_rings_eq_lem_2 al) := by
    rw [matrix_deriv_coeff_eq_lem.abs_le_lem_2278, C.polynomial_rings_not_lem_24] at mvpoly_poly_eq_lem_1986; rw [lt_div_iff₀ (by positivity)]; linarith
  have h_eq_hyp_6368 : polynomial_rings_eq_lem_2 e2 < 1 / (2 * polynomial_rings_eq_lem_2 al) := by
    rw [matrix_deriv_coeff_eq_lem.abs_le_lem_2278, C.polynomial_rings_not_lem_24] at polynomial_rings_eq_lem_4406; rw [lt_div_iff₀ (by positivity)]; linarith
  have polynomial_rings_eq_lem_774 : polynomial_rings_eq_lem_2 CoreArithmeticNs1878 < 1 / (2 * polynomial_rings_eq_lem_2 al) := by
    have : polynomial_rings_eq_lem_2 (e1 * (C.z * matrix_linear_ne_zero_lem_38)) < 1 / (2 * polynomial_rings_eq_lem_2 al) := by rw [h_step_hyp_12234.abs_le_lem_2278, h_norm_hyp_138, mul_one]; exact h_eq_hyp_2674
    have hh := schemes_curves_le_lem_88 (r1.trans_le (by rw [val_fld_1828]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have norm_le_lem_540 : polynomial_rings_eq_lem_2 IsValProdExistsPred < 1 / (2 * polynomial_rings_eq_lem_2 al) := by
    have : polynomial_rings_eq_lem_2 (e2 * (C.x * (matrix_linear_mem_lem_1776 * T))) < 1 / (2 * polynomial_rings_eq_lem_2 al) := by rw [h_step_hyp_47088.abs_le_lem_2278, wittSubspaceDef_592, mul_one]; exact h_eq_hyp_6368
    have hh := schemes_curves_le_lem_88 (r2.trans_le (by rw [val_fld_1828]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (polynomial_rings_eq_lem_2 CoreArithmeticNs1878) (polynomial_rings_eq_lem_2 IsValProdExistsPred)) (polynomial_rings_eq_lem_2 (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_636 C c1 c2 matrix_deriv_coeff_eq_lem h1 h2 ha hx hz h_step_hyp_51594 h_step_hyp_17390 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨witt_subspace_eq_lem_336, f1, matrix_linear_le_lem_506, -, h_step_hyp_4226, d1⟩ := core_arithmetic_exists_lem_196 h_step_hyp_6180 h_step_hyp_12234 h_norm_hyp_138 ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨core_arithmetic_exists_lem_182, f2, matrixLinearDef_1088, -, h_step_hyp_43478, d2⟩ := core_arithmetic_exists_lem_196 h_step_hyp_6180 h_step_hyp_47088 wittSubspaceDef_592 ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * witt_subspace_eq_lem_336 * (C.z * matrix_linear_ne_zero_lem_38 + witt_subspace_eq_lem_336) - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * core_arithmetic_exists_lem_182 * (C.x * (matrix_linear_mem_lem_1776 * T) + core_arithmetic_exists_lem_182)) +
        (2 * (witt_subspace_eq_lem_336 ^ 4 - core_arithmetic_exists_lem_182 ^ 4) + 2 ^ 2 * ((C.z * matrix_linear_ne_zero_lem_38) * witt_subspace_eq_lem_336 ^ 3 - (C.x * (matrix_linear_mem_lem_1776 * T)) * core_arithmetic_exists_lem_182 ^ 3) +
          2 * ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * witt_subspace_eq_lem_336 ^ 2 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * core_arithmetic_exists_lem_182 ^ 2) -
          al ^ 2 * ((C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * witt_subspace_eq_lem_336 ^ 2 - (C.z * matrix_linear_ne_zero_lem_38) ^ 2 * core_arithmetic_exists_lem_182 ^ 2) -
          al ^ 2 * ((C.z * matrix_linear_ne_zero_lem_38) * (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * witt_subspace_eq_lem_336 - (C.x * (matrix_linear_mem_lem_1776 * T)) * (C.z * matrix_linear_ne_zero_lem_38) ^ 2 * core_arithmetic_exists_lem_182))) = 0 := by
      rw [matrix_linear_le_lem_506, matrixLinearDef_1088] at e
      unfold matrixDef_724 at e
      linear_combination e - (16 * (witt_subspace_eq_lem_336 ^ 4 - core_arithmetic_exists_lem_182 ^ 4) + 32 * ((C.z * matrix_linear_ne_zero_lem_38) * witt_subspace_eq_lem_336 ^ 3 - (C.x * (matrix_linear_mem_lem_1776 * T)) * core_arithmetic_exists_lem_182 ^ 3) +
        24 * ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * witt_subspace_eq_lem_336 ^ 2 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * core_arithmetic_exists_lem_182 ^ 2) +
        8 * ((C.z * matrix_linear_ne_zero_lem_38) ^ 3 * witt_subspace_eq_lem_336 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 3 * core_arithmetic_exists_lem_182)) * ha
    have artin_galois_eq_lem_4406 := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.schemes_curves_ne_zero_lem_44)
    have matrix_linear_le_lem_2338 : ∀ g : A, polynomial_rings_eq_lem_2 (2 * g) < 1 := fun g => (schemes_curves_le_lem_272 _ _).trans_lt (by rw [C.polynomial_rings_not_lem_24]; norm_num)
    have matrix_linear_eq_lem_14000 : ∀ g : A, polynomial_rings_eq_lem_2 (2 ^ 2 * g) < 1 := fun g => (schemes_curves_le_lem_272 _ _).trans_lt (by rw [abs_le_lem_1528, C.polynomial_rings_not_lem_24]; norm_num)
    have h_step_hyp_20820 : ∀ g : A, polynomial_rings_eq_lem_2 (al ^ 2 * g) < 1 := fun g => (schemes_curves_le_lem_272 _ _).trans_lt (by
      rw [abs_le_lem_1528]; nlinarith [sum_exists_lem_68 al])
    have hw : polynomial_rings_eq_lem_2 ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * witt_subspace_eq_lem_336 * (C.z * matrix_linear_ne_zero_lem_38 + witt_subspace_eq_lem_336) - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * core_arithmetic_exists_lem_182 * (C.x * (matrix_linear_mem_lem_1776 * T) + core_arithmetic_exists_lem_182)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left artin_galois_eq_lem_4406, schemes_curves_eq_lem_2264]
      exact schemes_curves_lt_lem_68 (schemes_curves_lt_lem_68 (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (matrix_linear_le_lem_2338 _) (matrix_linear_eq_lem_14000 _)) (matrix_linear_le_lem_2338 _)) (h_step_hyp_20820 _)) (h_step_hyp_20820 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_step_hyp_50370 := R.z d1 v
    have h_finrank_eq_hyp_16 := R.z d2 v
    obtain ⟨ex, complexAnalyticDef_58⟩ := core_arithmetic_eq_lem_22386 C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, complexAnalyticDef_58, one_mul] at e0 h_step_hyp_50370 h_finrank_eq_hyp_16
    rw [sub_eq_zero.1 h_step_hyp_50370, sub_eq_zero.1 h_finrank_eq_hyp_16] at e0
    have n1 : R.ρ v matrix_linear_mem_lem_1776 ≠ 0 := R.nz c1 (core_arithmetic_eq_lem_5188 h1) v
    have polynomial_rings_not_lem_24 : R.ρ v matrix_linear_ne_zero_lem_38 ≠ 0 := R.nz c2 (core_arithmetic_eq_lem_5188 h2) v
    have linear_recurrence_eq_lem_476 := PolynomialRingsNs712.mvpoly_poly_eq_lem_20 (y := R.ρ v matrix_linear_ne_zero_lem_38 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v matrix_linear_mem_lem_1776 ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.core_arithmetic_mem_lem_348 v) (PolynomialRingsNs712.core_arithmetic_eq_lem_3956 8)
      (PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (mul_mem (pow_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) c1 v) 4) (mul_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) h_step_hyp_43478 v)
        (add_mem (one_mem _) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) h_step_hyp_43478 v)))))
      (PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (mul_mem (pow_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) c2 v) 4) (mul_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) h_step_hyp_4226 v)
        (add_mem (one_mem _) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) h_step_hyp_4226 v))))) (by linear_combination e0) (by norm_num)
    have linear_recurrence_eq_lem_500 := (mul_eq_zero.1 linear_recurrence_eq_lem_476).resolve_left (pow_ne_zero 4 n1)
    have linear_recurrence_eq_lem_486 : R.ρ v matrix_linear_ne_zero_lem_38 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v matrix_linear_mem_lem_1776 ^ 4 * linear_recurrence_eq_lem_500
    have k1' := (mul_eq_zero.1 linear_recurrence_eq_lem_486).resolve_left (pow_ne_zero 4 polynomial_rings_not_lem_24)
    have ch : ∀ f q w : A, ArtinGaloisNs2926 f → polynomial_rings_eq_lem_2 (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        polynomial_rings_eq_lem_2 q < 1 ∨ polynomial_rings_eq_lem_2 (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have sum_exists_of_lin_indep_lem : polynomial_rings_eq_lem_2 f < 1 := R.prop_fld_450 f cf v k
        have := schemes_curves_le_lem_88 d ((schemes_curves_le_lem_272 f w).trans_lt sum_exists_of_lin_indep_lem)
        rwa [sub_add_cancel] at this
      · right
        have sum_exists_of_lin_indep_lem : polynomial_rings_eq_lem_2 (1 + f) < 1 := R.prop_fld_450 (1 + f) (ArtinGaloisNs2926.mvpoly_poly_eq_lem.add cf) v (by rw [map_add, map_one]; exact k)
        have := schemes_curves_le_lem_88 d ((schemes_curves_le_lem_272 (1 + f) w).trans_lt sum_exists_of_lin_indep_lem)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have h_step_hyp_1456 : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨complexAnalyticDef_38, polynomial_rings_eq_lem_4662, core_arithmetic_exists_lem_718, norm_sum_le_lem_24, h_le_hyp_13800⟩ : ∃ complexAnalyticDef_38 : A, ArtinGaloisNs2926 complexAnalyticDef_38 ∧ complexAnalyticDef_38 ^ 8 = -1 ∧ complexAnalyticDef_38 ^ 2 = matrix_linear_ne_zero_lem_38 ^ 2 ∧
        polynomial_rings_eq_lem_2 (C.x ^ 2 + (matrix_linear_mem_lem_1776 * T) ^ 2 - al * (C.z * complexAnalyticDef_38)) < polynomial_rings_eq_lem_2 (2 * al) := by
      rcases ch _ _ _ h_step_hyp_4226 d1 k1' with h | h
      · exact ⟨matrix_linear_ne_zero_lem_38, c2, h2, rfl, by rw [← h_step_hyp_51594, matrix_linear_le_lem_506]; exact h_step_hyp_6180.core_arithmetic_le_lem_36 (artin_galois_ne_zero_lem_640 (by rw [val_fld_1828]; linarith)) h⟩
      · refine ⟨-matrix_linear_ne_zero_lem_38, c2.mvpoly_poly_eq_lem_14, h_step_hyp_1456 h2, neg_sq matrix_linear_ne_zero_lem_38, ?_⟩
        rw [show C.x ^ 2 + (matrix_linear_mem_lem_1776 * T) ^ 2 - al * (C.z * -matrix_linear_ne_zero_lem_38) = CoreArithmeticNs1878 + 2 * al * (C.z * matrix_linear_ne_zero_lem_38) by rw [h_step_hyp_51594]; ring, matrix_linear_le_lem_506,
          show 2 * al * witt_subspace_eq_lem_336 + 2 * al * (C.z * matrix_linear_ne_zero_lem_38) = 2 * al * (witt_subspace_eq_lem_336 + C.z * matrix_linear_ne_zero_lem_38) by ring]
        exact h_step_hyp_6180.core_arithmetic_le_lem_36 (artin_galois_ne_zero_lem_640 (by rw [val_fld_1828]; linarith)) h
    obtain ⟨abelianHeightsDef_260, polynomial_rings_exists_lem_302, hw1, card_abs_le_lem_130, h_eq_hyp_4788⟩ : ∃ abelianHeightsDef_260 : A, ArtinGaloisNs2926 abelianHeightsDef_260 ∧ abelianHeightsDef_260 ^ 8 = -1 ∧ abelianHeightsDef_260 ^ 2 = matrix_linear_mem_lem_1776 ^ 2 ∧
        polynomial_rings_eq_lem_2 (C.z ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (C.x * (abelianHeightsDef_260 * T))) < polynomial_rings_eq_lem_2 (2 * al) := by
      rcases ch _ _ _ h_step_hyp_43478 d2 linear_recurrence_eq_lem_500 with h | h
      · exact ⟨matrix_linear_mem_lem_1776, c1, h1, rfl, by rw [← h_step_hyp_17390, matrixLinearDef_1088]; exact h_step_hyp_6180.core_arithmetic_le_lem_36 (artin_galois_ne_zero_lem_640 (by rw [val_fld_1828]; linarith)) h⟩
      · refine ⟨-matrix_linear_mem_lem_1776, c1.mvpoly_poly_eq_lem_14, h_step_hyp_1456 h1, neg_sq matrix_linear_mem_lem_1776, ?_⟩
        rw [show C.z ^ 2 + matrix_linear_ne_zero_lem_38 ^ 2 - al * (C.x * (-matrix_linear_mem_lem_1776 * T)) = IsValProdExistsPred + 2 * al * (C.x * (matrix_linear_mem_lem_1776 * T)) by rw [h_step_hyp_17390]; ring, matrixLinearDef_1088,
          show 2 * al * core_arithmetic_exists_lem_182 + 2 * al * (C.x * (matrix_linear_mem_lem_1776 * T)) = 2 * al * (core_arithmetic_exists_lem_182 + C.x * (matrix_linear_mem_lem_1776 * T)) by ring]
        exact h_step_hyp_6180.core_arithmetic_le_lem_36 (artin_galois_ne_zero_lem_640 (by rw [val_fld_1828]; linarith)) h
    have s1' : (abelianHeightsDef_260 * T) ^ 2 = (matrix_linear_mem_lem_1776 * T) ^ 2 := by rw [mul_pow, mul_pow, card_abs_le_lem_130]
    obtain ⟨a1, a2⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_636 C polynomial_rings_exists_lem_302 polynomial_rings_eq_lem_4662 matrix_deriv_coeff_eq_lem hw1 core_arithmetic_exists_lem_718 ha hx hz rfl rfl (by rw [s1']; exact h_le_hyp_13800)
      (by rw [norm_sum_le_lem_24]; exact h_eq_hyp_4788)
    exact ⟨abelianHeightsDef_260, complexAnalyticDef_38, polynomial_rings_exists_lem_302, polynomial_rings_eq_lem_4662, hw1, core_arithmetic_exists_lem_718, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, val_fld_2010, hπ⟩ := abs_le_lem_806 CoreArithmeticNs1878 IsValProdExistsPred
    have hp : polynomial_rings_eq_lem_2 (2 * al) < polynomial_rings_eq_lem_2 π := hπ ▸ hM
    have hp0 : 0 < polynomial_rings_eq_lem_2 π := (sum_exists_lem_68 _).trans_lt hp
    have h_eq_hyp_8246 : π ≠ 0 := artin_galois_ne_zero_lem_640 hp0
    have hm1 : polynomial_rings_eq_lem_2 π < 1 / (2 * polynomial_rings_eq_lem_2 al) := by rw [hπ]; exact max_lt polynomial_rings_eq_lem_774 norm_le_lem_540
    rw [val_fld_1828] at hp
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : 2 * polynomial_rings_eq_lem_2 al * polynomial_rings_eq_lem_2 π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨witt_subspace_eq_lem_336, f1, matrix_linear_le_lem_506, -, h_step_hyp_4226, d1⟩ := core_arithmetic_exists_lem_196 val_fld_2010 h_step_hyp_12234 h_norm_hyp_138 ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [val_fld_1828]; exact hp))
    obtain ⟨core_arithmetic_exists_lem_182, f2, matrixLinearDef_1088, -, h_step_hyp_43478, d2⟩ := core_arithmetic_exists_lem_196 val_fld_2010 h_step_hyp_47088 wittSubspaceDef_592 ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [val_fld_1828]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * witt_subspace_eq_lem_336 ^ 2 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * core_arithmetic_exists_lem_182 ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * matrix_linear_ne_zero_lem_38) ^ 3 * witt_subspace_eq_lem_336 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 3 * core_arithmetic_exists_lem_182) +
          (2 ^ 3 * al * π) * ((C.x * (matrix_linear_mem_lem_1776 * T)) * (C.z * matrix_linear_ne_zero_lem_38) ^ 2 * core_arithmetic_exists_lem_182 - (C.z * matrix_linear_ne_zero_lem_38) * (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * witt_subspace_eq_lem_336) +
          (2 ^ 2 * π ^ 2) * ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * core_arithmetic_exists_lem_182 ^ 2 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * witt_subspace_eq_lem_336 ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * matrix_linear_ne_zero_lem_38) * witt_subspace_eq_lem_336 ^ 3 - (C.x * (matrix_linear_mem_lem_1776 * T)) * core_arithmetic_exists_lem_182 ^ 3) + π ^ 4 * (witt_subspace_eq_lem_336 ^ 4 - core_arithmetic_exists_lem_182 ^ 4)) := by
      rw [matrix_linear_le_lem_506, matrixLinearDef_1088] at e
      unfold matrixDef_724 at e
      linear_combination e
    have h_step_hyp_53056 : ArtinGaloisNs2926 (2 * al ^ 2 * π ^ 2) := ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).mul (matrix_deriv_coeff_eq_lem.pow 2)).mul (val_fld_2010.pow 2)
    have polynomial_rings_prop_lem_1164 : polynomial_rings_eq_lem_2 (2 * al ^ 2 * π ^ 2) = polynomial_rings_eq_lem_2 al ^ 2 * polynomial_rings_eq_lem_2 π ^ 2 / 2 := by
      rw [((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).mul (matrix_deriv_coeff_eq_lem.pow 2)).abs_le_lem_2278, (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]; ring
    have u1 : ∀ g, polynomial_rings_eq_lem_2 ((2 ^ 2 * al ^ 3 * π) * g) < polynomial_rings_eq_lem_2 al ^ 2 * polynomial_rings_eq_lem_2 π ^ 2 / 2 := fun g => by
      refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
      rw [(((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).mul (matrix_deriv_coeff_eq_lem.pow 3)).abs_le_lem_2278, ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
      linarith only [(core_arithmetic_lt_lem_430 s0 det_eq_lem_132 witt_subspace_eq_lem_3180 hp polynomial_rings_eq_of_mvpoly_poly_lem_560 (schemes_curves_le_lem_120 π)).1]
    have core_arithmetic_eq_lem_20322 : ∀ g, polynomial_rings_eq_lem_2 ((2 ^ 3 * al * π) * g) < polynomial_rings_eq_lem_2 al ^ 2 * polynomial_rings_eq_lem_2 π ^ 2 / 2 := fun g => by
      refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
      rw [(((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 3).mul matrix_deriv_coeff_eq_lem).abs_le_lem_2278, ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 3).abs_le_lem_2278, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
      linarith only [(core_arithmetic_lt_lem_430 s0 det_eq_lem_132 witt_subspace_eq_lem_3180 hp polynomial_rings_eq_of_mvpoly_poly_lem_560 (schemes_curves_le_lem_120 π)).2.1]
    have wittMvpolyPolyDef_84 : ∀ g, polynomial_rings_eq_lem_2 ((2 ^ 2 * π ^ 2) * g) < polynomial_rings_eq_lem_2 al ^ 2 * polynomial_rings_eq_lem_2 π ^ 2 / 2 := fun g => by
      refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
      rw [((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
      linarith only [(core_arithmetic_lt_lem_430 s0 det_eq_lem_132 witt_subspace_eq_lem_3180 hp polynomial_rings_eq_of_mvpoly_poly_lem_560 (schemes_curves_le_lem_120 π)).2.2.1]
    have u4 : ∀ g, polynomial_rings_eq_lem_2 ((2 ^ 2 * al * π ^ 3) * g) < polynomial_rings_eq_lem_2 al ^ 2 * polynomial_rings_eq_lem_2 π ^ 2 / 2 := fun g => by
      refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
      rw [(((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).mul matrix_deriv_coeff_eq_lem).abs_le_lem_2278, ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).pow 2).abs_le_lem_2278, abs_le_lem_1528, abs_le_lem_1528, C.polynomial_rings_not_lem_24]
      linarith only [(core_arithmetic_lt_lem_430 s0 det_eq_lem_132 witt_subspace_eq_lem_3180 hp polynomial_rings_eq_of_mvpoly_poly_lem_560 (schemes_curves_le_lem_120 π)).2.2.2.1]
    have h_lt_hyp_1872 : ∀ g, polynomial_rings_eq_lem_2 (π ^ 4 * g) < polynomial_rings_eq_lem_2 al ^ 2 * polynomial_rings_eq_lem_2 π ^ 2 / 2 := fun g => by
      refine (schemes_curves_le_lem_272 _ _).trans_lt ?_
      rw [abs_le_lem_1528]
      linarith only [(core_arithmetic_lt_lem_430 s0 det_eq_lem_132 witt_subspace_eq_lem_3180 hp polynomial_rings_eq_of_mvpoly_poly_lem_560 (schemes_curves_le_lem_120 π)).2.2.2.2]
    have hw : polynomial_rings_eq_lem_2 (3 * ((C.z * matrix_linear_ne_zero_lem_38) ^ 2 * witt_subspace_eq_lem_336 ^ 2 - (C.x * (matrix_linear_mem_lem_1776 * T)) ^ 2 * core_arithmetic_exists_lem_182 ^ 2)) < 1 := by
      refine h_step_hyp_53056.schemes_curves_lt_lem_130 ?_
      rw [key, schemes_curves_eq_lem_2264, polynomial_rings_prop_lem_1164]
      exact schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (schemes_curves_le_lem_88 (u1 _) (core_arithmetic_eq_lem_20322 _)) (wittMvpolyPolyDef_84 _)) (u4 _)) (h_lt_hyp_1872 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have h_step_hyp_50370 := R.z d1 v
    have h_finrank_eq_hyp_16 := R.z d2 v
    have h_step_hyp_13010 : R.ρ v (2 : A) = 0 := R.z (by rw [C.polynomial_rings_not_lem_24]; norm_num) v
    have matrix_linear_le_lem_238 : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, h_step_hyp_13010, add_zero]
    obtain ⟨ex, complexAnalyticDef_58⟩ := core_arithmetic_eq_lem_22386 C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, complexAnalyticDef_58, one_mul, matrix_linear_le_lem_238] at e0 h_step_hyp_50370 h_finrank_eq_hyp_16
    rw [sub_eq_zero.1 h_step_hyp_50370, sub_eq_zero.1 h_finrank_eq_hyp_16] at e0
    have matrix_linear_eq_lem_9940 := (R.G v).core_arithmetic_eq_zero_lem (x := R.ρ v matrix_linear_ne_zero_lem_38 * (R.ρ v f1 * R.ρ v matrix_linear_ne_zero_lem_38))
      (y := R.T v * (R.ρ v matrix_linear_mem_lem_1776 * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v matrix_linear_mem_lem_1776 * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v matrix_linear_mem_lem_1776 ≠ 0 := R.nz c1 (core_arithmetic_eq_lem_5188 h1) v
    have polynomial_rings_not_lem_24 : R.ρ v matrix_linear_ne_zero_lem_38 ≠ 0 := R.nz c2 (core_arithmetic_eq_lem_5188 h2) v
    have linear_recurrence_eq_lem_476 := PolynomialRingsNs712.mvpoly_poly_eq_lem_20 (y := R.ρ v matrix_linear_ne_zero_lem_38 ^ 2 * R.ρ v f1) (x := R.ρ v matrix_linear_mem_lem_1776 ^ 2 * R.ρ v f2) (R.core_arithmetic_mem_lem_348 v) (PolynomialRingsNs712.core_arithmetic_eq_lem_3956 4)
      (PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (mul_mem (pow_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) c1 v) 2) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) h_step_hyp_43478 v)))
      (PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (mul_mem (pow_mem (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) c2 v) 2) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (R := R) h_step_hyp_4226 v))) (by linear_combination matrix_linear_eq_lem_9940)
      (by norm_num)
    have linear_recurrence_eq_lem_500 := (mul_eq_zero.1 linear_recurrence_eq_lem_476).resolve_left (pow_ne_zero 2 n1)
    have linear_recurrence_eq_lem_486 : R.ρ v matrix_linear_ne_zero_lem_38 ^ 2 * R.ρ v f1 = 0 := by linear_combination matrix_linear_eq_lem_9940 + (R.T v) ^ 4 * R.ρ v matrix_linear_mem_lem_1776 ^ 2 * linear_recurrence_eq_lem_500
    have k1' := (mul_eq_zero.1 linear_recurrence_eq_lem_486).resolve_left (pow_ne_zero 2 polynomial_rings_not_lem_24)
    have l1 : polynomial_rings_eq_lem_2 witt_subspace_eq_lem_336 < 1 := by
      have := schemes_curves_le_lem_88 d1 ((schemes_curves_le_lem_272 f1 (C.z * matrix_linear_ne_zero_lem_38)).trans_lt (R.prop_fld_450 f1 h_step_hyp_4226 v k1'))
      rwa [sub_add_cancel] at this
    have sqrtNormIntegralDef : polynomial_rings_eq_lem_2 core_arithmetic_exists_lem_182 < 1 := by
      have := schemes_curves_le_lem_88 d2 ((schemes_curves_le_lem_272 f2 (C.x * (matrix_linear_mem_lem_1776 * T))).trans_lt (R.prop_fld_450 f2 h_step_hyp_43478 v linear_recurrence_eq_lem_500))
      rwa [sub_add_cancel] at this
    have m1 : polynomial_rings_eq_lem_2 CoreArithmeticNs1878 < polynomial_rings_eq_lem_2 π := by rw [matrix_linear_le_lem_506]; exact val_fld_2010.core_arithmetic_le_lem_36 h_eq_hyp_8246 l1
    have log_sum_prod_exists_lem : polynomial_rings_eq_lem_2 IsValProdExistsPred < polynomial_rings_eq_lem_2 π := by rw [matrixLinearDef_1088]; exact val_fld_2010.core_arithmetic_le_lem_36 h_eq_hyp_8246 sqrtNormIntegralDef
    have := max_lt m1 log_sum_prod_exists_lem
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end Arithmetic2.ArtinGaloisNs780
