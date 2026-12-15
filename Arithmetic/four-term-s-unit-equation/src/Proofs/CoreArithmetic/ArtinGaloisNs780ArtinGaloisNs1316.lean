import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart5
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticExistsPart4
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic3402

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t

structure ArtinGaloisNs1316 (C : CoreArithmeticNs104 K t) (al p q k l r s j : coreArithmeticDef_1030 K t) : Prop where
  matrix_deriv_coeff_eq_lem : ArtinGaloisNs2926 al
  cp : ArtinGaloisNs2926 p
  matrix_linear_prop_of_prime_lem_26 : ArtinGaloisNs2926 q
  coreArithmeticDef_926 : ArtinGaloisNs2926 k
  cl : ArtinGaloisNs2926 l
  val_lt_lem_128 : ArtinGaloisNs2926 j
  h2 : al ^ 4 = 2
  one : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  matrixLinearDef_1292 : SchemesCurvesNs400 2 r
  subsetLogPrice : SchemesCurvesNs400 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', SchemesCurvesNs400 3 y ∧ SchemesCurvesNs400 3 y' ∧ polynomial_rings_eq_lem_2 (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ polynomial_rings_eq_lem_2 (al ^ 13)
  polynomial_rings_not_lem_24 : ∃ y y', SchemesCurvesNs400 3 y ∧ SchemesCurvesNs400 3 y' ∧ polynomial_rings_eq_lem_2 (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ polynomial_rings_eq_lem_2 (al ^ 13)
  hw : ∀ (L : List (ℕ × coreArithmeticDef_1030 K t)) (π S y₀ y₁ : coreArithmeticDef_1030 K t), (L.Forall fun q => SchemesCurvesNs400 q.1 q.2) → ArtinGaloisNs2926 π → polynomial_rings_eq_lem_2 (2 : coreArithmeticDef_1030 K t) ≤ polynomial_rings_eq_lem_2 π →
    SchemesCurvesNs400 3 y₀ → SchemesCurvesNs400 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : PolynomialRingsNs6 K t, R.ConvexMeasureNs74 L ∧
      ∃ y y', R.CoreArithmeticNs3170 3 y ∧ R.CoreArithmeticNs3170 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  IsMvpolyPolyCoeffNeZeroPred : ∃ S, polynomial_rings_eq_lem_2 (S ^ 2 - T) < 1
  matrix_linear_le_lem_2040 : ∀ π g d d', ArtinGaloisNs2926 π → π ≠ 0 → r = π * g → ArtinGaloisNs2926 d → ArtinGaloisNs2926 d' → polynomial_rings_eq_lem_2 (g - (d * T ^ 2 + d' * C.z)) < 1 → polynomial_rings_eq_lem_2 g < 1
  polynomial_rings_le_lem_1078 : ∀ π g d d', ArtinGaloisNs2926 π → π ≠ 0 → s = π * g → ArtinGaloisNs2926 d → ArtinGaloisNs2926 d' → polynomial_rings_eq_lem_2 (g - (d * 1 + d' * (C.x * T))) < 1 → polynomial_rings_eq_lem_2 g < 1

namespace ArtinGaloisNs1316
variable {C : CoreArithmeticNs104 K t} {al p q k l r s j : coreArithmeticDef_1030 K t} (N : ArtinGaloisNs1316 C al p q k l r s j)
include N
theorem absDef_20 : al ≠ 0 := by rintro rfl; exact C.schemes_curves_ne_zero_lem_44 (by simpa using N.h2.symm)
theorem polynomial_rings_le_lem_12 : polynomial_rings_eq_lem_2 al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem core_arithmetic_exists_lem_772 {y m f g : coreArithmeticDef_1030 K t} (ideal_norm_ideal_iff_lem : ArtinGaloisNs2926 y) (hy : polynomial_rings_eq_lem_2 (al ^ 7) < polynomial_rings_eq_lem_2 y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', SchemesCurvesNs400 3 u ∧ SchemesCurvesNs400 3 u' ∧ ∀ (R : PolynomialRingsNs6 K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', SchemesCurvesNs400 3 u ∧ SchemesCurvesNs400 3 u' ∧ ∀ (R : PolynomialRingsNs6 K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.matrix_deriv_coeff_eq_lem; have := N.cp; have := N.matrix_linear_prop_of_prime_lem_26; have := N.coreArithmeticDef_926; have := N.cl; have := N.val_lt_lem_128; have := C.convexMeasureDef_464; have := C.submoduleZmodDef_2
  have lt : polynomial_rings_eq_lem_2 (al ^ 13) < polynomial_rings_eq_lem_2 (al ^ 6 * y) :=
    (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt ((N.matrix_deriv_coeff_eq_lem.pow 6).up (pow_ne_zero 6 N.absDef_20) hy)
  have key : ∀ {X S V y₀ y₁ : coreArithmeticDef_1030 K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → SchemesCurvesNs400 3 y₀ → SchemesCurvesNs400 3 y₁ →
      (∃ z z', SchemesCurvesNs400 3 z ∧ SchemesCurvesNs400 3 z' ∧ polynomial_rings_eq_lem_2 (j * X - (T ^ 7 * z + z')) ≤ polynomial_rings_eq_lem_2 (al ^ 13)) →
      ∃ u u', SchemesCurvesNs400 3 u ∧ SchemesCurvesNs400 3 u' ∧ ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl matrixLinearDef_936 g1 ⟨z, z', submoduleZmodDef_2, val_fld_1648, h⟩
    exact C.convexMeasureDef_860 (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_358 h (schemes_curves_le_lem_272 _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := core_arithmetic_exists_lem_1046 N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := core_arithmetic_exists_lem_138 N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', det_eq_lem_344, h_step_hyp_5932, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', convexMeasureDef_860, h_step_hyp_29190, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.polynomial_rings_not_lem_24)
  refine ⟨⟨u, u', det_eq_lem_344, h_step_hyp_5932, fun R v => ?_⟩, w, w', convexMeasureDef_860, h_step_hyp_29190, fun R v => ?_⟩
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982] at this
    c2 (R.G v).two, this
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982] at this
    c2 (R.G v).two, this
theorem mvpoly_poly_weighted_homog_le_lem_2 (L : List (ℕ × coreArithmeticDef_1030 K t)) {y m f : coreArithmeticDef_1030 K t} (hL : L.Forall fun q => SchemesCurvesNs400 q.1 q.2) (ideal_norm_ideal_iff_lem : ArtinGaloisNs2926 y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : PolynomialRingsNs6 K t, R.ConvexMeasureNs74 L ∧
      ∃ z z', R.CoreArithmeticNs3170 3 z ∧ R.CoreArithmeticNs3170 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.matrix_deriv_coeff_eq_lem; have := N.cp; have := N.matrix_linear_prop_of_prime_lem_26; have := N.coreArithmeticDef_926; have := N.cl; have := C.convexMeasureDef_464; have := C.submoduleZmodDef_2
  obtain ⟨W, e⟩ := core_arithmetic_exists_lem_576 N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', submoduleZmodDef_2, val_fld_1648, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg polynomial_rings_eq_lem_2 (by linear_combination al ^ 2 * hr - N.h2)).trans_le (schemes_curves_le_lem_272 (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', submoduleZmodDef_2, val_fld_1648, fun v => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, -, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982] at this
  c2 (R.G v).two, this
theorem coreArithmeticDef_324 {R : PolynomialRingsNs6 K t} (o : R.CoreArithmeticNs3170 1 fun _ => 1) (core_arithmetic_prop_lem_698 : R.CoreArithmeticNs3170 1 R.T) {π f g a b d : coreArithmeticDef_1030 K t} {i : ∀ v, R.κ v}
    (val_fld_2010 : ArtinGaloisNs2926 π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (matrix_deriv_coeff_eq_lem : ArtinGaloisNs2926 a) (IsCoreArithmeticLtPred24 : ArtinGaloisNs2926 b) (cd : ArtinGaloisNs2926 d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.CoreArithmeticNs3170 2 fun v => R.ρ v f) (hg : R.CoreArithmeticNs3170 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    polynomial_rings_eq_lem_2 f < 1 ∧ polynomial_rings_eq_lem_2 g < 1 := by
  have h_step_hyp_12280 : R.CoreArithmeticNs3170 1 fun v => R.T v := core_arithmetic_prop_lem_698
  obtain ⟨c, cc, hc⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_368 (j := 2) (k := 2) o core_arithmetic_prop_lem_698 hi 0 0
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by tac_step_4 o) fun v => by c2 (R.G v).two, e2 v)
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => R.ρ v f + R.ρ v b) (by tac_step_4 o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.matrix_linear_le_lem_2040 π f c b val_fld_2010 h0 hr cc IsCoreArithmeticLtPred24 ((R.ker _).2 fun v => ?_),
    N.polynomial_rings_le_lem_1078 π g (c + d) a val_fld_2010 h0 hs (cc.add cd) matrix_deriv_coeff_eq_lem ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem core_arithmetic_exists_lem_424 : polynomial_rings_eq_lem_2 (al ^ 7) < polynomial_rings_eq_lem_2 (al ^ 2) := (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt
  ((N.matrix_deriv_coeff_eq_lem.pow 2).core_arithmetic_le_lem_36 (pow_ne_zero 2 N.absDef_20) ((schemes_curves_le_lem_272 al (al ^ 4)).trans_lt N.polynomial_rings_le_lem_12))
theorem core_arithmetic_le_lem_90 : ∃ m, ArtinGaloisNs2926 m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.matrix_linear_prop_of_prime_lem_26; have := N.coreArithmeticDef_926; have := N.cl
  have matrixDef_390 : ArtinGaloisNs2926 (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.matrix_deriv_coeff_eq_lem.pow 2).discr_finrank_dvd_lem (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := matrixDef_390.discr_finrank_dvd_lem h.le
    have h_step_hyp_33116 := matrixDef_390.schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', det_eq_lem_344, h_step_hyp_5932, e⟩, -⟩ := N.core_arithmetic_exists_lem_772 (f := θ * r) (g := θ * s) matrixDef_390 (N.core_arithmetic_exists_lem_424.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨det_eq_lem_344, h_step_hyp_5932⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z h_step_hyp_33116, map_one] at this
    exact PolynomialRingsNs712.core_arithmetic_mem_lem_904 (R.core_arithmetic_mem_lem_348 R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm matrixDef_390, hm⟩
theorem det_eq_lem_278 [IsAlgClosed K] : polynomial_rings_eq_lem_2 r < 1 ∧ polynomial_rings_eq_lem_2 s < 1 := by
  have := N.cp; have := N.matrix_linear_prop_of_prime_lem_26; have := N.coreArithmeticDef_926; have := N.cl
  have cont_deriv_norm_eq_lem_4 : ArtinGaloisNs2926 (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.core_arithmetic_le_lem_90
  obtain ⟨d, hd, cd, -⟩ := (N.matrix_deriv_coeff_eq_lem.pow 2).discr_finrank_dvd_lem (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := cont_deriv_norm_eq_lem_4.discr_finrank_dvd_lem h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.mvpoly_poly_weighted_homog_le_lem_2 [] trivial cont_deriv_norm_eq_lem_4 (mul_one _).symm hθ
    have := e R.root
    rw [R.z (cont_deriv_norm_eq_lem_4.schemes_curves_lt_lem_130 ((congrArg polynomial_rings_eq_lem_2 hθ.symm).trans_lt h)), map_one] at this
    exact PolynomialRingsNs712.core_arithmetic_mem_lem_904 (R.core_arithmetic_mem_lem_348 R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd cont_deriv_norm_eq_lem_4
  obtain ⟨n, h_cont_hyp_104, hn⟩ := (cm.core_arithmetic_prop_lem_12 cd).matrix_linear_exists_of_poly_lem four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', det_eq_lem_344, h_step_hyp_5932, e1⟩, w, w', convexMeasureDef_860, h_step_hyp_29190, e2⟩ := N.core_arithmetic_exists_lem_772 (N.matrix_deriv_coeff_eq_lem.pow 2) N.core_arithmetic_exists_lem_424 hm rfl rfl
  obtain ⟨R, ⟨o, core_arithmetic_prop_lem_698, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', matrix_linear_eq_lem_9940⟩ := N.mvpoly_poly_weighted_homog_le_lem_2
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.matrixLinearDef_1292, N.subsetLogPrice, det_eq_lem_344, h_step_hyp_5932, convexMeasureDef_860, h_step_hyp_29190⟩ (N.matrix_deriv_coeff_eq_lem.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.IsMvpolyPolyCoeffNeZeroPred
  replace hr : R.CoreArithmeticNs3170 2 fun v => R.ρ v r := hr
  replace hs : R.CoreArithmeticNs3170 2 fun v => R.ρ v s := hs
  replace hu' : R.CoreArithmeticNs3170 3 fun v => R.ρ v u' := hu'
  replace hw : R.CoreArithmeticNs3170 3 fun v => R.ρ v w := hw
  have h_step_hyp_12280 : R.CoreArithmeticNs3170 1 fun v => R.T v := core_arithmetic_prop_lem_698
  choose i hi a ha b hb f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360 linear_recurrence_iff_lem_14 using fun v => PolynomialRingsNs712.core_arithmetic_prop_lem_2732 (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.core_arithmetic_mem_lem_348 v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 h_cont_hyp_104 v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := matrix_linear_eq_lem_9940 v; rwa [map_one, one_mul] at this)
  obtain ⟨a', matrix_deriv_coeff_eq_lem, matrix_linear_eq_lem_13958⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_368 (j := 6) (k := 9) o core_arithmetic_prop_lem_698 ha 1 2 (PolynomialRingsNs6.CoreArithmeticNs3170.congr (by tac_step_4 o) linear_recurrence_eq_lem_228)
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (by tac_step_4 o) linear_recurrence_eq_lem_836)
  obtain ⟨b', IsCoreArithmeticLtPred24, artin_galois_le_lem_2990⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_368 (j := 9) (k := 6) o core_arithmetic_prop_lem_698 hb 2 1 (PolynomialRingsNs6.CoreArithmeticNs3170.congr (by tac_step_4 o) linear_recurrence_eq_lem_360)
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (by tac_step_4 o) linear_recurrence_iff_lem_14)
  exact N.coreArithmeticDef_324 o core_arithmetic_prop_lem_698 (d := d + a' ^ 2 + b' ^ 2) ArtinGaloisNs2926.mvpoly_poly_eq_lem one_ne_zero (one_mul _).symm (one_mul _).symm matrix_deriv_coeff_eq_lem IsCoreArithmeticLtPred24 (by cn) hi hr hs
    (fun v => by rw [← artin_galois_le_lem_2990 v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← matrix_linear_eq_lem_13958 v, ← artin_galois_le_lem_2990 v]; linear_combination f2 v
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 [IsAlgClosed K] : polynomial_rings_eq_lem_2 r ≤ polynomial_rings_eq_lem_2 (al ^ 5) ∧ polynomial_rings_eq_lem_2 s ≤ polynomial_rings_eq_lem_2 (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.core_arithmetic_le_lem_90
  obtain ⟨r1, s1⟩ := N.det_eq_lem_278
  obtain ⟨core_arithmetic_le_lem_1694, -, e1⟩ := abs_le_lem_806 r s
  obtain ⟨y, ideal_norm_ideal_iff_lem, e⟩ := abs_le_lem_806 core_arithmetic_le_lem_1694 m
  rw [e1] at e
  have mvpoly_poly_eq_lem_1986 := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have polynomial_rings_eq_lem_4406 := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : polynomial_rings_eq_lem_2 y ≤ polynomial_rings_eq_lem_2 (al ^ 5) from ⟨mvpoly_poly_eq_lem_1986.trans h, polynomial_rings_eq_lem_4406.trans h⟩
  refine le_of_not_gt fun h => ?_
  have sumDef_200 := artin_galois_ne_zero_lem_640 ((sum_exists_lem_68 _).trans_lt h)
  obtain ⟨f, hf, -, convexMeasureDef_320⟩ := ideal_norm_ideal_iff_lem.discr_finrank_dvd_lem mvpoly_poly_eq_lem_1986
  obtain ⟨g, hg, -, h_step_hyp_19418⟩ := ideal_norm_ideal_iff_lem.discr_finrank_dvd_lem polynomial_rings_eq_lem_4406
  obtain ⟨n, hn, h_cont_hyp_104, -⟩ := ideal_norm_ideal_iff_lem.discr_finrank_dvd_lem ((le_max_right _ _).trans e.ge)
  replace h_cont_hyp_104 := h_cont_hyp_104 cm
  obtain ⟨⟨u, u', det_eq_lem_344, h_step_hyp_5932, e2⟩, -⟩ := N.core_arithmetic_exists_lem_772 (m := n) (f := f) (g := g) ((N.matrix_deriv_coeff_eq_lem.pow 2).mul ideal_norm_ideal_iff_lem)
    ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt ((N.matrix_deriv_coeff_eq_lem.pow 2).up (pow_ne_zero 2 N.absDef_20) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, core_arithmetic_prop_lem_698, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨convexMeasureDef_320 _ N.matrixLinearDef_1292, h_step_hyp_19418 _ N.subsetLogPrice, det_eq_lem_344, h_step_hyp_5932⟩
  replace hr : R.CoreArithmeticNs3170 2 fun v => R.ρ v f := hr
  replace hs : R.CoreArithmeticNs3170 2 fun v => R.ρ v g := hs
  replace hu : R.CoreArithmeticNs3170 3 fun v => R.ρ v u := hu
  replace hu' : R.CoreArithmeticNs3170 3 fun v => R.ρ v u' := hu'
  have h_step_hyp_12280 : R.CoreArithmeticNs3170 1 fun v => R.T v := core_arithmetic_prop_lem_698
  have matrix_linear_eq_lem_9940 : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 using fun v => PolynomialRingsNs712.core_arithmetic_exists_lem_524 (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.core_arithmetic_mem_lem_348 v) (hr.1 v) (hs.1 v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 h_cont_hyp_104 v) (hu.1 v) (hu'.1 v) (matrix_linear_eq_lem_9940 v)
  obtain ⟨a', matrix_deriv_coeff_eq_lem, matrix_linear_eq_lem_13958⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_368 (j := 3) (k := 7) o core_arithmetic_prop_lem_698 ha 0 0 (hu.congr fun v => by linear_combination -linear_recurrence_eq_lem_228 v)
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by tac_step_4 o) fun v => by c2 (R.G v).two, matrix_linear_eq_lem_9940 v + R.T v ^ 7 * linear_recurrence_eq_lem_228 v)
  obtain ⟨b', IsCoreArithmeticLtPred24, artin_galois_le_lem_2990⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_368 (j := 4) (k := 3) o core_arithmetic_prop_lem_698 hb 0 0
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by tac_step_4 o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * matrix_linear_eq_lem_13958 v)
    (hu'.congr fun v => by linear_combination -linear_recurrence_eq_lem_836 v)
  obtain ⟨c1, matrix_linear_eq_lem_12938⟩ := N.coreArithmeticDef_324 o core_arithmetic_prop_lem_698 ideal_norm_ideal_iff_lem sumDef_200 hf hg matrix_deriv_coeff_eq_lem IsCoreArithmeticLtPred24 h_cont_hyp_104 hi hr hs (fun v => by rw [← artin_galois_le_lem_2990 v]; exact f1 v)
    fun v => by rw [← matrix_linear_eq_lem_13958 v]; exact f2 v
  have combinatoricsGraphDef_634 := matrix_linear_eq_lem_9940 R.root
  rw [R.z c1, R.z matrix_linear_eq_lem_12938] at combinatoricsGraphDef_634
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (zero_mem _)).mono (by decide)
  have combinatoricsGraphDef_290 := R.prop_fld_450 _ h_cont_hyp_104 _ (PolynomialRingsNs712.cont_eq_zero_lem (R.core_arithmetic_mem_lem_348 R.root) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 h_cont_hyp_104 _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination combinatoricsGraphDef_634)).1
  exact (max_lt (max_lt ((congrArg polynomial_rings_eq_lem_2 hf).trans_lt (ideal_norm_ideal_iff_lem.core_arithmetic_le_lem_36 sumDef_200 c1)) ((congrArg polynomial_rings_eq_lem_2 hg).trans_lt (ideal_norm_ideal_iff_lem.core_arithmetic_le_lem_36 sumDef_200 matrix_linear_eq_lem_12938)))
    ((congrArg polynomial_rings_eq_lem_2 hn).trans_lt (ideal_norm_ideal_iff_lem.core_arithmetic_le_lem_36 sumDef_200 combinatoricsGraphDef_290))).ne e.symm
end ArtinGaloisNs1316

end Arithmetic2.ArtinGaloisNs780
