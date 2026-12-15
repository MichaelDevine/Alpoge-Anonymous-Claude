import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic3402

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

theorem core_arithmetic_exists_lem_500 {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem core_arithmetic_eq_lem_8222 {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    c2 two, (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem PolynomialRingsNs712.core_arithmetic_exists_lem_328 {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (linear_recurrence_eq_lem_476 : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (sum_eq_lem_1098 : s ^ 2 + s = k * (1 + t) ^ 2)
    (coreArithmeticDef_1504 : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, matrix_linear_eq_lem_9940⟩ := PolynomialRingsNs712.sqrtNormIntegralDef ht hg hu hu' e2
  rw [matrix_linear_eq_lem_9940] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have submoduleZmodDef_2 : G.H t 6 z := by rw [hz]; hh
  have h1 := (PolynomialRingsNs712.witt_subspace_prop_lem_2 (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (PolynomialRingsNs712.core_arithmetic_eq_lem_3956 3) (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz + h * t * (s + 1) * sum_eq_lem_1098)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (PolynomialRingsNs712.witt_subspace_prop_lem_2 (G := G) (t := t) (j := 0) (y := c + h * k * s) (PolynomialRingsNs712.core_arithmetic_eq_lem_3956 1) submoduleZmodDef_2 (by hh) (by c2 two, hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := PolynomialRingsNs712.propIndicator ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by c2 two, (h * k) ^ 2 * sum_eq_lem_1098 + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * polynomial_rings_eq_lem_4406 - h * k * z * mvpoly_poly_eq_lem_1986
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 linear_recurrence_eq_lem_476))
  obtain ⟨d, hd, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := PolynomialRingsNs712.matrix_linear_prop_of_mvpoly_poly_lem_16 ht ha hb hh' hi hh' (PolynomialRingsNs712.core_arithmetic_le_lem_1308 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨d, hd, rfl, by rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]; ring, by rw [matrix_linear_eq_lem_662]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t
theorem MatrixLinearNs1586.primeCardDef {C : CoreArithmeticNs104 K t} {m s r : coreArithmeticDef_1030 K t} (N : MatrixLinearNs1586 C m 1 s (r - s)) (matrixLinearDef_1292 : SchemesCurvesNs400 1 r) : polynomial_rings_eq_lem_2 (r ^ 2 + r * T) < 1 := by
  by_contra log_eventually_lem_8
  have subsetLogPrice := N.ga; have cm := N.val_fld_852; have := C.convexMeasureDef_464; have := C.submoduleZmodDef_2; have := C.gp; have := C.val_fld_1648; have := C.val_fld_5336
  have m0 := N.core_arithmetic_ne_zero_lem_264
  have hx : C.x = T + m * r := by linear_combination N.hx
  have hm : polynomial_rings_eq_lem_2 m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← abs_le_lem_1528, show m ^ 4 = 2 by linear_combination -N.two, C.polynomial_rings_not_lem_24]; norm_num)
  have convexMeasureDef_866 : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have separable_eq_lem_16 : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have IsMvpolyPolyCoeffEventuallyPred : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, convexMeasureDef_866, separable_eq_lem_16, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := core_arithmetic_exists_lem_500 m s 1 N.two
  obtain ⟨W', hW'⟩ := core_arithmetic_exists_lem_500 m r T N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).discr_finrank_dvd_lem (g := (r ^ 2 + r * T) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * T ^ 3))
    (core_arithmetic_le_lem_2528 two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := IdealStruct62 ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - T ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * T = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, a1 + (ψ W + ψ W') * g1))
  have h_le_hyp_10430 : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z hm] at this
    exact (R.G v).core_arithmetic_eq_zero_lem (by linear_combination -this)
  have matrix_linear_mem_lem_616 : SchemesCurvesNs400 3 (0 : coreArithmeticDef_1030 K t) := (SchemesCurvesNs400.combinatoricsGraphDef_36 ArtinGaloisNs2926.mvpoly_poly_eq_lem_20).mono (by decide)
  obtain ⟨k, coreArithmeticDef_926, hk⟩ : ∃ k, ArtinGaloisNs2926 k ∧ polynomial_rings_eq_lem_2 (s ^ 2 + s - k ^ 2 * (1 + T) ^ 2) < 1 := by
    obtain ⟨u, u', det_eq_lem_344, h_step_hyp_5932, e2⟩ := C.logFinPlaceDef (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) matrix_linear_mem_lem_616 matrix_linear_mem_lem_616
      ((congrArg polynomial_rings_eq_lem_2 (by rw [hW]; ring)).trans_lt ((cm.pow 8).core_arithmetic_le_lem_36 (pow_ne_zero 8 m0)
        ((schemes_curves_le_lem_272 m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, core_arithmetic_prop_lem_698, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.abs_prod_le_lem [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + T) + 1 * (r - s) * (T + m * s)) ^ 4 * C.p) ⟨subsetLogPrice, matrixLinearDef_1292, det_eq_lem_344, h_step_hyp_5932⟩ ArtinGaloisNs2926.mvpoly_poly_eq_lem
      (by rw [schemes_curves_eq_zero_lem_50, one_pow, one_mul, pow_two]; exact (schemes_curves_le_lem_272 _ _).trans_lt hm) matrix_linear_mem_lem_616 matrix_linear_mem_lem_616 (by simp [schemes_curves_eq_zero_lem_124, schemes_curves_eq_zero_lem_50])
    replace hs : R.CoreArithmeticNs3170 1 fun v => R.ρ v s := hs
    replace hu : R.CoreArithmeticNs3170 3 fun v => R.ρ v u := hu
    have h_step_hyp_12280 : R.CoreArithmeticNs3170 1 fun v => R.T v := core_arithmetic_prop_lem_698
    choose c hc matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 using fun v => PolynomialRingsNs712.core_arithmetic_exists_lem_462 (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.core_arithmetic_mem_lem_348 v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (h_le_hyp_10430 R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rw [R.z hm, IsMvpolyPolyCoeffEventuallyPred] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rwa [IsMvpolyPolyCoeffEventuallyPred] at this)
    obtain ⟨d, cd, hd⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_120 (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o core_arithmetic_prop_lem_698 hc 1 1 (by tac_step_4 o)
      (fun v d b => PolynomialRingsNs712.core_arithmetic_exists_lem_180 d b) (hu.congr fun v => (matrix_linear_eq_lem_9940 v).symm) (PolynomialRingsNs6.CoreArithmeticNs3170.congr (by tac_step_4 o) fun v => (matrix_linear_eq_lem_662 v).symm)
    obtain ⟨k, coreArithmeticDef_926, rfl⟩ := cd.matrix_linear_exists_of_poly_lem four_pos
    refine ⟨k, coreArithmeticDef_926, (R.ker _).2 fun v => ?_⟩
    have := matrix_linear_eq_lem_662 v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 (PolynomialRingsNs6.convexMeasureDef_12 (R.G v) 2 _ _ (by linear_combination this))
  have sum_eq_lem_1098 : ∀ (R : PolynomialRingsNs6 K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : polynomial_rings_eq_lem_2 (r ^ 2 + r * T - k ^ 2 * (1 + T) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := sum_eq_lem_1098 R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    linear_combination this - h_le_hyp_10430 R₀ v
  have matrix_eq_lem_630 : polynomial_rings_eq_lem_2 k = 1 := le_antisymm (schemes_curves_le_lem_120 _) (le_of_not_gt fun b => log_eventually_lem_8 ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt
    (schemes_curves_le_lem_88 hk' ((schemes_curves_le_lem_272 k (k * (1 + T) ^ 2)).trans_lt b))))
  obtain ⟨j, val_lt_lem_128, hj⟩ : ∃ j, ArtinGaloisNs2926 j ∧ polynomial_rings_eq_lem_2 (C.p - j * C.x * C.z) ≤ polynomial_rings_eq_lem_2 (m ^ 2) := by
    have matrix_linear_eq_lem_4104 : polynomial_rings_eq_lem_2 (m * k) = polynomial_rings_eq_lem_2 m := by rw [cm.abs_le_lem_2278, matrix_eq_lem_630, mul_one]
    have mvpoly_poly_eq_lem_1986 := (C.matrixDef_798 (y := -(C.z * (T * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by gg) (by gg)).trans
      ((congrArg polynomial_rings_eq_lem_2 (by rw [← C.artinGaloisDef_44, hW]; ring)).trans_le
        (schemes_curves_le_lem_272 (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [schemes_curves_eq_lem_2264, C.core_arithmetic_prop_of_tendsto_lem_2 fun R v => by rw [separable_eq_lem_16]; exact one_ne_zero,
      C.core_arithmetic_prop_of_tendsto_lem_2 fun R v => by rw [convexMeasureDef_866]; exact PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v), max_le_iff] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 : ∀ {x y : coreArithmeticDef_1030 K t}, x = m ^ 2 * y → polynomial_rings_eq_lem_2 y < 1 → polynomial_rings_eq_lem_2 x < polynomial_rings_eq_lem_2 (m * k) ^ 2 := fun e h => by
      rw [matrix_linear_eq_lem_4104, ← abs_le_lem_1528, e]; exact (cm.pow 2).core_arithmetic_le_lem_36 (pow_ne_zero 2 m0) h
    obtain ⟨j, val_lt_lem_128, hj⟩ := C.core_arithmetic_exists_lem_826 (cm.mul coreArithmeticDef_926) cm ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 (artin_galois_ne_zero_lem_640 ((schemes_curves_ne_zero_lem_188 m0).trans_eq matrix_linear_eq_lem_4104.symm)) matrix_linear_eq_lem_4104.ge (sum_exists_lem_68 _)
      (polynomial_rings_eq_lem_4406 (by rw [N.hz]; ring) hk) (polynomial_rings_eq_lem_4406 (by rw [hx]; ring) hk') (by simpa using mvpoly_poly_eq_lem_1986.1) (by simpa using mvpoly_poly_eq_lem_1986.2)
    rw [matrix_linear_eq_lem_4104, cm.abs_le_lem_2278, mul_div_cancel_left₀ _ (schemes_curves_ne_zero_lem_188 m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, val_lt_lem_128, hj⟩
  have sep : ∀ (n : ℕ) (R : PolynomialRingsNs6 K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := PolynomialRingsNs712.zero' (R.core_arithmetic_mem_lem_348 w) hy ((PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 hx).mul (PolynomialRingsNs712.H.coeff_abs_eq_zero_lem.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 polynomial_rings_eq_lem_4406).resolve_right (pow_ne_zero n (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 w))), mvpoly_poly_eq_lem_1986⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, c1, matrix_linear_eq_lem_12938, -, -, ho⟩ := C.core_arithmetic_exists_lem_1020 (k := 2) (f := T ^ 2) (f' := 1) (g := s ^ 2 + s) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by gg)
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (linear_recurrence_eq_lem_486 * T ^ 2 + linear_recurrence_eq_lem_500 * 1) = g := ⟨_, rfl⟩
  have mvpolyPolyDef_250 : SchemesCurvesNs400 2 g := by rw [← hg]; gg
  obtain ⟨L1, -, e1⟩ := abs_le_lem_806 (g ^ 2) (linear_recurrence_eq_lem_486 ^ 2 + linear_recurrence_eq_lem_500 ^ 2)
  obtain ⟨L, artinGaloisDef_1328, eL⟩ := abs_le_lem_806 L1 m
  rw [e1] at eL
  obtain ⟨y, ideal_norm_ideal_iff_lem, rfl⟩ := artinGaloisDef_1328.matrix_linear_exists_of_poly_lem two_pos
  have polynomial_rings_eq_lem_3516 := (le_max_right _ _).trans eL.ge
  have p0 := (schemes_curves_ne_zero_lem_188 m0).trans_le polynomial_rings_eq_lem_3516
  have sumDef_200 := artin_galois_ne_zero_lem_640 p0
  have m1 : polynomial_rings_eq_lem_2 (m ^ 2) < polynomial_rings_eq_lem_2 (y ^ 2) := ((congrArg polynomial_rings_eq_lem_2 (pow_two m)).trans_lt (cm.core_arithmetic_le_lem_36 m0 hm)).trans_le polynomial_rings_eq_lem_3516
  obtain ⟨G, rfl, -, h_step_hyp_22126⟩ := ideal_norm_ideal_iff_lem.discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace mvpolyPolyDef_250 := h_step_hyp_22126 2 mvpolyPolyDef_250
  obtain ⟨i, hi, ci, -⟩ := artinGaloisDef_1328.discr_finrank_dvd_lem (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := artinGaloisDef_1328.discr_finrank_dvd_lem polynomial_rings_eq_lem_3516
  replace ci := ci (by cn)
  replace ch := ch cm
  have hg' : s ^ 2 + s = linear_recurrence_eq_lem_486 * T ^ 2 + linear_recurrence_eq_lem_500 + y * G := by linear_combination hg
  obtain ⟨u, u', det_eq_lem_344, h_step_hyp_5932, e2⟩ := C.logFinPlaceDef (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (linear_recurrence_eq_lem_486 ^ 4 * T * C.p))
    (y' := m ^ 8 * (linear_recurrence_eq_lem_500 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by cn) (by gg) (by gg)
    ((congrArg polynomial_rings_eq_lem_2 (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - T ^ 7 * (linear_recurrence_eq_lem_486 ^ 4 * T * C.p) - (linear_recurrence_eq_lem_500 ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by
      obtain ⟨B, _, ψ, hψ⟩ := core_arithmetic_mem_lem_4 (K := K) (t := t) (schemes_curves_ne_zero_lem_188 (pow_ne_zero 2 sumDef_200))
      have g1 := (hψ _).2 (core_arithmetic_ne_zero_lem_184 m1 m1.le)
      have g2 := (hψ _).2 (core_arithmetic_ne_zero_lem_184 ((cm.core_arithmetic_le_lem_36 (g := C.p - T) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, IsMvpolyPolyCoeffEventuallyPred, sub_self])).trans_le polynomial_rings_eq_lem_3516) polynomial_rings_eq_lem_3516)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, core_arithmetic_prop_lem_698, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.abs_prod_le_lem [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * T ^ 5 + (1 + T) ^ 4 * G ^ 2 * T + h * (s ^ 3 * T + r ^ 3 * T ^ 6 + s * T ^ 5)))
    (y₀ := j * (r ^ 2 + linear_recurrence_eq_lem_486 ^ 2 * T * (C.x * C.z) + m * (r ^ 2 * s + r * T)))
    (y₁ := j * (s ^ 2 * T + linear_recurrence_eq_lem_500 ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨subsetLogPrice, matrixLinearDef_1292, mvpolyPolyDef_250, det_eq_lem_344, h_step_hyp_5932⟩ artinGaloisDef_1328
    (by rwa [one_pow, one_mul]) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := core_arithmetic_mem_lem_4 (K := K) (t := t) p0
      have g1 := (hψ _).2 (artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 hm)
      have g2 := (hψ _).2 m1
      have coreArithmeticDef_2204 := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have polynomial_rings_le_lem_1128 := congrArg ψ hh'
      have polynomial_rings_le_lem_1056 := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 coreArithmeticDef_2204 a0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := core_arithmetic_eq_lem_8222 two a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 g1 g2
      generalize (ψ s * (1 + ψ T) + 1 * (ψ r - ψ s) * (ψ T + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * coreArithmeticDef_2204)
  replace hG : R.CoreArithmeticNs3170 2 fun v => R.ρ v G := hG
  replace hu : R.CoreArithmeticNs3170 3 fun v => R.ρ v u := hu
  have h_step_hyp_12280 : R.CoreArithmeticNs3170 1 fun v => R.T v := core_arithmetic_prop_lem_698
  choose d hd matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 using fun v => PolynomialRingsNs712.core_arithmetic_exists_lem_328 (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.core_arithmetic_mem_lem_348 v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (coreArithmeticDef_926.pow 2) v) (R.nz (coreArithmeticDef_926.pow 2) (by rw [abs_le_lem_1528, matrix_eq_lem_630, one_pow]) v) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 ci v)
    (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (sum_eq_lem_1098 R v)
    ((h_le_hyp_10430 R v).symm.trans (sum_eq_lem_1098 R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (schemes_curves_le_lem_120 _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [IsMvpolyPolyCoeffEventuallyPred, convexMeasureDef_866, separable_eq_lem_16] at a1
      rwa [mul_right_cancel₀ (PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 (R.core_arithmetic_mem_lem_348 v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, IsMvpolyPolyCoeffEventuallyPred] at this)
  obtain ⟨d', cd, hd'⟩ := PolynomialRingsNs6.core_arithmetic_exists_lem_120 (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o core_arithmetic_prop_lem_698 hd 1 0 (by tac_step_4 o)
    (fun v d b => PolynomialRingsNs712.core_arithmetic_exists_lem_180 d b) (hu.congr fun v => (matrix_linear_eq_lem_8308 v).symm)
    (PolynomialRingsNs6.CoreArithmeticNs3170.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by tac_step_4 o) fun v => by c2 (R.G v).two, matrix_linear_eq_lem_662 v)
  obtain ⟨d1, combinatoricsGraphDef_634, f1⟩ := cd.matrix_linear_exists_of_poly_lem two_pos
  obtain ⟨d2, combinatoricsGraphDef_290, f2⟩ := (cd.add ci).matrix_linear_exists_of_poly_lem two_pos
  have h_le_hyp_672 := ho y G d1 d2 ideal_norm_ideal_iff_lem (left_ne_zero_of_mul (pow_two y ▸ sumDef_200)) hg combinatoricsGraphDef_634 combinatoricsGraphDef_290 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have polynomial_rings_le_lem_1128 := matrix_linear_eq_lem_662 v
    rw [hd' v] at polynomial_rings_le_lem_1128
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 polynomial_rings_le_lem_1128 ⊢
    exact sub_eq_zero.2 ((R.G v).core_arithmetic_eq_zero_lem (by c2 (R.G v).two, polynomial_rings_le_lem_1128 + R.T v ^ 4 * a1 + a2)))
  have polynomial_rings_le_lem_1128 := matrix_linear_eq_lem_662 R.root
  rw [R.z h_le_hyp_672, zero_pow two_ne_zero] at polynomial_rings_le_lem_1128
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (PolynomialRingsNs6.mvpoly_poly_eq_lem_10 ci _)) polynomial_rings_le_lem_1128.symm
  rw [matrix_linear_mem_lem_1776, zero_add] at matrix_linear_ne_zero_lem_38
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 ((congrArg polynomial_rings_eq_lem_2 (pow_two G)).trans_lt ((schemes_curves_le_lem_272 _ _).trans_lt h_le_hyp_672))
  · rw [hi]; exact artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 (R.prop_fld_450 _ ci _ matrix_linear_ne_zero_lem_38)
  · exact (congrArg polynomial_rings_eq_lem_2 hh').trans_lt (artinGaloisDef_1328.core_arithmetic_le_lem_36 sumDef_200 (R.prop_fld_450 _ ch _ (matrix_linear_eq_lem_9940 R.root)))

end Arithmetic2.ArtinGaloisNs780
