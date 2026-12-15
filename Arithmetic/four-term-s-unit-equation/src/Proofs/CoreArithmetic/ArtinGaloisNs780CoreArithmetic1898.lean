import Proofs.CoreArithmetic.CoreArithmeticStepNs2IdealExistsPrime

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Arithmetic2.CoreArithmeticNs2070

theorem core_arithmetic_prop_lem_1898 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p k l w b c G i h n Q u a d : B}
    (hs : s ^ 2 + t + p ^ 2 * s - (p ^ 2 * (1 + p ^ 2 * h) * Q + k * t ^ 2 + l * 1) = (p ^ 2) ^ 2 * G)
    (hr : r ^ 2 = Q + (p ^ 2) ^ 2 * n) (hu : (1 + p ^ 2 * h) ^ 2 + u = (p ^ 2) ^ 2 * i)
    (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r) (h_dvd_hyp_98 : (p ^ 2) ^ 8 = 0) :
    (t + (p ^ 2) ^ 2 * u * (a + p ^ 2 * d)) ^ 2 + (1 + ((p ^ 2) ^ 2 * u) ^ 2 * (1 + (p ^ 2) ^ 2 * (k + b ^ 2))) * t ^ 2 -
      ((p ^ 2) ^ 2 * u) ^ 2 * ((1 + p ^ 2 * w) ^ 2 + (p ^ 2) ^ 2 * (l + c ^ 2 + (1 + p ^ 2 * w))) *
        (1 + (p ^ 2) ^ 2 * u * a) = 0 := by
  have has_deriv_eq_lem_62 : d ^ 2 = b ^ 2 * t ^ 2 + c ^ 2 + p ^ 2 * r ^ 2 := by c2 two, (d + b * t + c + p * r) * hd
  generalize p ^ 2 = f at *
  c2 two, f ^ 4 * u ^ 2 * ((a + 1 + t + f * (s + w) + f ^ 2) * ha + f ^ 2 * has_deriv_eq_lem_62 + f ^ 2 * hs + f ^ 3 * hr + f ^ 2 * a * hu) +
    u ^ 2 * (G + Q * h + a * c ^ 2 * u + a * f * u * w + a * h ^ 2 + a * i + a * l * u + a * u * w ^ 2 + a * u + f * n) * h_dvd_hyp_98
theorem core_arithmetic_eq_lem_25446 {e f x : ℝ} (e0 : 0 < e) (e1 : e < 1) (linear_recurrence_eq_lem_96 : 0 < f) (f1 : f < 1)
    (h : x ≤ max ((e ^ 2) ^ 2) (f ^ 2 * e ^ 2)) (h1 : e ^ 3 < e ^ 2 * f → x = e ^ 2 * f)
    (h2 : e ^ 2 * f < e ^ 3 → x = e ^ 3) : e = f := by
  have p : 0 < e ^ 2 := by positivity
  have a : ∀ {u v : ℝ}, u < v → e ^ 2 * u < e ^ 2 * v := fun z => mul_lt_mul_of_pos_left z p
  rcases lt_trichotomy e f with b | b | b
  · rw [h1 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < f by nlinarith)])
      (by linarith [a (show f ^ 2 < f by nlinarith)]))).elim
  · exact b
  · rw [h2 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < e by nlinarith)])
      (by linarith [a (show f ^ 2 < e by nlinarith)]))).elim

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "T" => coeff_abs_eq_zero_lem K t
theorem CoreArithmeticStepNs2.fin {C : CoreArithmeticNs104 K t} {μ π a δ s w b c r n Q : coreArithmeticDef_1030 K t} (N : CoreArithmeticStepNs2 C μ π a δ s w b c r n Q)
    (sp : ∀ k k' m, ArtinGaloisNs2926 k → ArtinGaloisNs2926 k' → ArtinGaloisNs2926 m → m ≠ 0 → polynomial_rings_eq_lem_2 (T * C.x' - C.x * C.t' - k * C.x * T) ≤ polynomial_rings_eq_lem_2 (μ * m) →
      polynomial_rings_eq_lem_2 (C.z' - k' * C.z) ≤ polynomial_rings_eq_lem_2 (μ * m) → ∃ j, ArtinGaloisNs2926 j ∧ polynomial_rings_eq_lem_2 (C.p - j * C.x * C.z) ≤ polynomial_rings_eq_lem_2 m) :
    polynomial_rings_eq_lem_2 ((π ^ 2) ^ 16) = 1 / 2 ∧ polynomial_rings_eq_lem_2 (μ ^ 8 - 2) < 1 / 2 ∧
    (∃ k k', ArtinGaloisNs2926 k ∧ ArtinGaloisNs2926 k' ∧ polynomial_rings_eq_lem_2 (C.z ^ 8 - k * T ^ 8 - k') ≤ polynomial_rings_eq_lem_2 ((π ^ 2) ^ 28)) ∧
    (∃ j, ArtinGaloisNs2926 j ∧ polynomial_rings_eq_lem_2 (C.p - j * C.x * C.z) ≤ polynomial_rings_eq_lem_2 ((π ^ 2) ^ 24)) ∧ ∃ k k', ArtinGaloisNs2926 k ∧ ArtinGaloisNs2926 k' ∧ polynomial_rings_eq_lem_2 (k - 1) < 1 ∧
      polynomial_rings_eq_lem_2 (k' ^ 4 - 2) < 1 / 2 ∧ polynomial_rings_eq_lem_2 (C.x ^ 2 + k * T ^ 2 - k' * C.z) ≤ polynomial_rings_eq_lem_2 ((π ^ 2) ^ 8) := by
  have := N.val_fld_2010; have := N.mvpolyPolyDef_574; have := N.cc; have := N.IsCoreArithmeticLtPred24
  have val_fld_852 := N.val_fld_852
  have val_fld_1126 := N.val_fld_1126
  have core_arithmetic_ne_zero_lem_264 := N.toMatrixLinearNs1586.core_arithmetic_ne_zero_lem_264
  have schemesCurvesDef_408 := N.toMatrixLinearNs1586.schemesCurvesDef_408
  have hφ : polynomial_rings_eq_lem_2 (π ^ 2) < 1 := (congrArg polynomial_rings_eq_lem_2 (pow_two π)).trans_lt ((schemes_curves_le_lem_272 _ _).trans_lt N.hπ)
  obtain ⟨abelianHeightsDef_526, h0⟩ := core_arithmetic_exists_lem_370 μ _ a N.two
  rw [← N.hz] at h0
  obtain ⟨j, val_lt_lem_128, hj⟩ : ∃ j, ArtinGaloisNs2926 j ∧ polynomial_rings_eq_lem_2 (C.p - j * C.x * C.z) ≤ polynomial_rings_eq_lem_2 (μ ^ 7) := by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := N.both (m := μ * μ ^ 7) ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 (by
      rw [h0, zero_mul, zero_mul, sub_zero, mul_assoc, ← pow_succ']; exact schemes_curves_le_lem_272 _ _)
    exact sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 7 core_arithmetic_ne_zero_lem_264) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨e, k, l, g, L, ce, coreArithmeticDef_926, cl, hg, hL, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ :=
    N.ideal_exists_of_prime_lem val_lt_lem_128 (hj.trans ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_272 (μ ^ 2) (μ ^ 5))))
  have ne : polynomial_rings_eq_lem_2 e ^ 2 = polynomial_rings_eq_lem_2 μ := by
    rw [← abs_le_lem_1528, ← schemes_curves_eq_lem_2264 μ]
    refine schemes_curves_eq_lem_1568 ?_
    rw [sub_neg_eq_add, schemes_curves_eq_lem_2264]
    refine (polynomial_rings_eq_lem_4406.trans hL).trans_lt (max_lt ((congrArg polynomial_rings_eq_lem_2 (pow_two μ)).trans_lt (val_fld_852.core_arithmetic_le_lem_36 core_arithmetic_ne_zero_lem_264 N.hμ)) ?_)
    exact (congrArg polynomial_rings_eq_lem_2 (by ring)).trans_lt (val_fld_852.core_arithmetic_le_lem_36 core_arithmetic_ne_zero_lem_264 ((schemes_curves_le_lem_272 _ (π ^ 2)).trans_lt hφ))
  have coreArithmeticDef_570 : polynomial_rings_eq_lem_2 e = polynomial_rings_eq_lem_2 (π ^ 2) := by
    have a1 : polynomial_rings_eq_lem_2 (μ * π ^ 2) = polynomial_rings_eq_lem_2 e ^ 2 * polynomial_rings_eq_lem_2 (π ^ 2) := by rw [val_fld_852.abs_le_lem_2278, ne]
    refine core_arithmetic_eq_lem_25446 (x := polynomial_rings_eq_lem_2 (μ * π ^ 2 + e ^ 3)) (schemes_curves_ne_zero_lem_188 fun z => (schemes_curves_ne_zero_lem_188 core_arithmetic_ne_zero_lem_264).ne' (by rw [← ne, z, schemes_curves_eq_zero_lem_124]; norm_num))
      (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [ne, one_pow]; exact N.hμ)) (schemes_curves_ne_zero_lem_188 schemesCurvesDef_408) hφ ?_ (fun z => ?_) fun z => ?_
    · rw [ne, ← abs_le_lem_1528, ← abs_le_lem_1528, ← (val_fld_1126.pow 2).abs_le_lem_2278]; exact polynomial_rings_eq_lem_3516.trans hL
    · rw [← a1] at z ⊢
      exact schemes_curves_eq_lem_1568 (by rwa [add_sub_cancel_left, abs_le_lem_1528])
    · rw [← a1, ← abs_le_lem_1528] at z
      rw [← abs_le_lem_1528]; exact schemes_curves_eq_lem_1568 (by rwa [add_sub_cancel_right])
  have nm : polynomial_rings_eq_lem_2 μ = polynomial_rings_eq_lem_2 ((π ^ 2) ^ 2) := by rw [← ne, coreArithmeticDef_570, abs_le_lem_1528 (π ^ 2)]
  have IsMatrixLinearLePred76 : max (polynomial_rings_eq_lem_2 (μ ^ 2)) (polynomial_rings_eq_lem_2 ((π ^ 2) ^ 2 * μ)) ≤ polynomial_rings_eq_lem_2 (((π ^ 2) ^ 2) ^ 2) := by
    rw [(val_fld_1126.pow 2).abs_le_lem_2278, abs_le_lem_1528 μ, abs_le_lem_1528 ((π ^ 2) ^ 2), nm, ← pow_two, max_self]
  replace hL := hL.trans IsMatrixLinearLePred76
  obtain ⟨η, rfl, core_arithmetic_eq_lem_22240, -⟩ := val_fld_1126.discr_finrank_dvd_lem coreArithmeticDef_570.le
  replace core_arithmetic_eq_lem_22240 := core_arithmetic_eq_lem_22240 ce
  have h_step_hyp_62738 : polynomial_rings_eq_lem_2 η = 1 := by
    rw [val_fld_1126.abs_le_lem_2278] at coreArithmeticDef_570; exact mul_left_cancel₀ (schemes_curves_ne_zero_lem_188 schemesCurvesDef_408).ne' (coreArithmeticDef_570.trans (mul_one _).symm)
  obtain ⟨u, rfl, matrix_linear_eq_lem_2250, -⟩ := (val_fld_1126.pow 2).discr_finrank_dvd_lem nm.le
  replace matrix_linear_eq_lem_2250 := matrix_linear_eq_lem_2250 val_fld_852
  obtain ⟨G, rfl, -⟩ := (val_fld_1126.pow 2).discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 two_ne_zero (mvpoly_poly_eq_lem_1986.trans hL))
  obtain ⟨m, rfl, -⟩ := (val_fld_1126.pow 2).discr_finrank_dvd_lem (core_arithmetic_le_lem_2528 two_ne_zero (N.hn.trans IsMatrixLinearLePred76))
  obtain ⟨i, h4, -⟩ := ((val_fld_1126.pow 2).pow 2).discr_finrank_dvd_lem (polynomial_rings_eq_lem_4406.trans hL)
  obtain ⟨x, hx, -⟩ := ((val_fld_1126.pow 2).pow 2).discr_finrank_dvd_lem (polynomial_rings_eq_lem_3516.trans hL)
  replace h4 : η ^ 2 + u = (π ^ 2) ^ 2 * i := mul_left_cancel₀ (pow_ne_zero 2 schemesCurvesDef_408) (by linear_combination h4)
  replace hx : u + η ^ 3 = π ^ 2 * x := mul_left_cancel₀ (pow_ne_zero 3 schemesCurvesDef_408) (by linear_combination hx)
  obtain ⟨h, hη, -⟩ := val_fld_1126.discr_finrank_dvd_lem (g := η - 1) (by
    have := schemes_curves_le_lem_272 (π ^ 2) (x - π ^ 2 * i)
    rwa [show π ^ 2 * (x - π ^ 2 * i) = η ^ 2 * (η - 1) by linear_combination h4 - hx, (core_arithmetic_eq_lem_22240.pow 2).abs_le_lem_2278, abs_le_lem_1528 η, h_step_hyp_62738,
      one_pow, one_mul] at this)
  obtain rfl : η = 1 + π ^ 2 * h := by linear_combination hη
  obtain ⟨R, -⟩ := C.red [] trivial
  have finrank_exists_lem_34 : ∀ v, R.ρ v u = 1 := fun v => by
    have := congrArg (R.ρ v) h4
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z N.hπ] at this
    c2 (R.G v).two, this
  have det_eq_lem_278 : ∀ {y z : coreArithmeticDef_1030 K t}, y = 2 * z → (∀ v, R.ρ v z = 0) → polynomial_rings_eq_lem_2 y < 1 / 2 := fun a1 a2 =>
    ((congrArg polynomial_rings_eq_lem_2 a1).trans_lt ((ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 2).core_arithmetic_le_lem_36 C.schemes_curves_ne_zero_lem_44 ((R.ker _).2 a2))).trans_eq C.polynomial_rings_not_lem_24
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, c1, h_le_hyp_13938, hβ⟩ : ∃ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500, ArtinGaloisNs2926 linear_recurrence_eq_lem_486 ∧ ArtinGaloisNs2926 linear_recurrence_eq_lem_500 ∧ polynomial_rings_eq_lem_2 (C.z ^ 8 - ((π ^ 2) ^ 2 * u) ^ 8 * linear_recurrence_eq_lem_486 * T ^ 8 -
      (1 + ((π ^ 2) ^ 2 * u) ^ 8 * linear_recurrence_eq_lem_500)) ≤ polynomial_rings_eq_lem_2 ((π ^ 2) ^ 28) := by
    refine ⟨1 + (π ^ 2) ^ 8 * k ^ 4, (1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4), by cn, by cn, ?_⟩
    obtain ⟨B, _, ψ, g1, hψ⟩ := IdealStruct62 ((π ^ 2) ^ 12)
    obtain ⟨W, hW, -⟩ := (val_fld_1126.pow 12).discr_finrank_dvd_lem (hψ (a ^ 8 + (π ^ 2) ^ 8 * a ^ 4 - (1 + (π ^ 2) ^ 8 * k ^ 4) * T ^ 8 -
      ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4))) (by
        have a0 := congrArg ψ N.two
        have a1 := congrArg (fun y => ψ y ^ 4) (show s ^ 2 + T + π ^ 2 * s =
          k * T ^ 2 + l + π ^ 2 * ((1 + π ^ 2 * h) * Q + π ^ 2 * G) by linear_combination hg)
        rw [show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
        generalize (1 + π ^ 2 * h) * Q + π ^ 2 * G = y at a1
        generalize 1 + π ^ 2 * w = z
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
        have two : (2 : B) = 0 := by linear_combination a0 + ψ u ^ 4 * ψ π ^ 8 * g1
        c2 two, ψ π ^ 16 * a1 + ψ y ^ 4 * g1))
    exact (congrArg polynomial_rings_eq_lem_2 (by linear_combination h0 + ((π ^ 2) ^ 2 * u) ^ 8 * hW)).trans_le
      (schemes_curves_le_lem_272 _ (u ^ 8 * (W + (π ^ 2) ^ 8 * u ^ 2 * abelianHeightsDef_526)))
  have derivDef_100 : polynomial_rings_eq_lem_2 u = 1 := le_antisymm (schemes_curves_le_lem_120 _) (le_of_not_gt fun z => one_ne_zero ((finrank_exists_lem_34 R.root).symm.trans (R.z z _)))
  refine ⟨?_, det_eq_lem_278 (z := u ^ 4 - 1) (by linear_combination -u ^ 4 * N.two) fun v => ?_,
    ⟨_, _, (val_fld_852.pow 8).mul c1, ArtinGaloisNs2926.mvpoly_poly_eq_lem.add ((val_fld_852.pow 8).mul h_le_hyp_13938), hβ⟩, ?_,
    1 + ((π ^ 2) ^ 2 * u) ^ 2 * (1 + (π ^ 2) ^ 2 * (k + b ^ 2)),
    ((π ^ 2) ^ 2 * u) ^ 2 * ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))), by cn, by cn, ?_, ?_, ?_⟩
  · rw [← C.polynomial_rings_not_lem_24, show (2 : coreArithmeticDef_1030 K t) = u ^ 4 * (π ^ 2) ^ 16 by linear_combination N.two, (matrix_linear_eq_lem_2250.pow 4).abs_le_lem_2278, abs_le_lem_1528 u, derivDef_100,
      one_pow, one_mul]
  · rw [map_sub, map_pow, finrank_exists_lem_34, map_one, one_pow, sub_self]
  · obtain ⟨W, hW, -⟩ := (val_fld_1126.pow 28).discr_finrank_dvd_lem hβ
    obtain ⟨V, hV, -⟩ := (val_fld_852.pow 7).discr_finrank_dvd_lem hj
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := N.both (m := (π ^ 2) ^ 28) ((val_fld_852.pow 8).mul c1) ((val_fld_852.pow 8).mul h_le_hyp_13938) val_lt_lem_128
      ((congrArg polynomial_rings_eq_lem_2 (by linear_combination C.p * hW + ((π ^ 2) ^ 2 * u) ^ 8 * (linear_recurrence_eq_lem_486 * T ^ 8 + linear_recurrence_eq_lem_500) * hV)).trans_le
        (schemes_curves_le_lem_272 _ (W * C.p + (π ^ 2) ^ 2 * u ^ 15 * (linear_recurrence_eq_lem_486 * T ^ 8 + linear_recurrence_eq_lem_500) * V)))
    have e : polynomial_rings_eq_lem_2 ((π ^ 2) ^ 28) = polynomial_rings_eq_lem_2 ((π ^ 2) ^ 2 * u * (π ^ 2) ^ 26) := by
      rw [show (π ^ 2) ^ 2 * u * (π ^ 2) ^ 26 = u * (π ^ 2) ^ 28 by ring, matrix_linear_eq_lem_2250.abs_le_lem_2278, derivDef_100, one_mul]
    obtain ⟨j', artin_galois_prop_lem_84, hj'⟩ := sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 26 schemesCurvesDef_408) (mvpoly_poly_eq_lem_1986.trans e.le) (polynomial_rings_eq_lem_4406.trans e.le)
    exact ⟨j', artin_galois_prop_lem_84, hj'.trans ((congrArg polynomial_rings_eq_lem_2 (by ring)).trans_le (schemes_curves_le_lem_272 ((π ^ 2) ^ 24) ((π ^ 2) ^ 2)))⟩
  · rw [add_sub_cancel_left, pow_two ((π ^ 2) ^ 2 * u), mul_assoc]; exact (schemes_curves_le_lem_272 _ _).trans_lt N.hμ
  · have a1 : ∀ v, R.ρ v ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))) = 1 := fun v => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z N.hπ]; ring
    generalize (1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w)) = y at a1
    exact det_eq_lem_278 (z := u ^ 4 * y ^ 4 - 1) (by linear_combination -u ^ 4 * y ^ 4 * N.two) fun v => by
      rw [map_sub, map_mul, map_pow, map_pow, finrank_exists_lem_34, a1, map_one]; ring
  · obtain ⟨B, _, ψ, g1, hψ⟩ := IdealStruct62 ((π ^ 2) ^ 8)
    refine hψ _ ?_
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ hg
    have a2 := congrArg ψ N.hr
    have a3 := congrArg ψ h4
    have polynomial_rings_le_lem_1128 := congrArg ψ N.ha
    have polynomial_rings_le_lem_1056 := congrArg ψ N.hd
    rw [N.hx, N.hz]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ⊢
    exact core_arithmetic_prop_lem_1898 (by rw [a0, g1, mul_zero]) a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 g1

end Arithmetic2.ArtinGaloisNs780
